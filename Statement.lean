import Mathlib
/-! OEIS A297917 (R. H. Hardin, Jan 08 2018), offset 1: number of n X 2 0..1 arrays with every
element equal to 1, 2, 3 or 4 king-move adjacent elements, with upper left element zero.
Data 1,4,17,61,216,793,2907,10622,… .

Marked empirical in the entry:
  Hardin: a(n) = 3a(n-1) + a(n-2) + 4a(n-3) + 4a(n-4) for n>5 (so n ≥ 6; it fails at n = 5:
  216 ≠ 220, so the printed range is correct);
  Colin Barker (Feb 19 2018): g.f. x(1+x+4x^2+2x^3-4x^4)/(1-3x-x^2-4x^3-4x^4).
"Element equal to k adjacent elements" = exactly k of its king-move neighbors (Chebyshev
distance 1 inside the array, 3 to 5 of them) have the same value. A brute-force row DP of this
reading reproduces the OEIS data, and both formulas hold through n = 60 (Math Proofs,
research/scan-20261207/hardin.py). The recurrence is stated in ℕ (it has only positive
coefficients, so no subtraction in the equation; n - 1 ... n - 4 are safe since n ≥ 6). The g.f.
sums over n ≥ 1 (offset 1), so its x^0 coefficient is 0.
Framing: proves Hardin's empirical recurrence and Barker's empirical g.f.; no published proof
found; routine transfer-matrix result, not novel mathematics. -/
open PowerSeries
namespace OEIS297917

/-- Cells p, q of the n × 2 array are king-move neighbors: distinct, with row and column
indices each differing by at most 1 (Chebyshev distance 1). -/
def kingAdj {n : ℕ} (p q : Fin n × Fin 2) : Bool :=
  decide (p ≠ q ∧ (p.1 : ℕ) ≤ q.1 + 1 ∧ (q.1 : ℕ) ≤ p.1 + 1 ∧ (p.2 : ℕ) ≤ q.2 + 1 ∧ (q.2 : ℕ) ≤ p.2 + 1)

/-- Number of king-move neighbors of cell p whose value equals the value at p. -/
def sameNbrs {n : ℕ} (A : Fin n × Fin 2 → Bool) (p : Fin n × Fin 2) : ℕ :=
  (Finset.univ.filter (fun q => kingAdj p q = true ∧ A q = A p)).card

/-- Every element is equal to 1, 2, 3 or 4 of its king-move adjacent elements. -/
def Valid {n : ℕ} (A : Fin n × Fin 2 → Bool) : Bool :=
  decide (∀ p, sameNbrs A p = 1 ∨ sameNbrs A p = 2 ∨ sameNbrs A p = 3 ∨ sameNbrs A p = 4)

/-- A297917(n): number of n × 2 0..1 arrays (false = 0, true = 1) with every element equal to
1, 2, 3 or 4 king-move adjacent elements, with upper left element zero (offset 1). -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin n × Fin 2 → Bool =>
    (∀ h : 0 < n, A (⟨0, h⟩, 0) = false) ∧ Valid A = true)).card

theorem main :
    (∀ n : ℕ, 6 ≤ n → a n = 3 * a (n - 1) + a (n - 2) + 4 * a (n - 3) + 4 * a (n - 4)) ∧
    ((X : ℚ⟦X⟧) * (1 + X + 4 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4) * (1 - 3 * X - X ^ 2 - 4 * X ^ 3 - 4 * X ^ 4)⁻¹ =
      PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))) := by
  sorry

end OEIS297917

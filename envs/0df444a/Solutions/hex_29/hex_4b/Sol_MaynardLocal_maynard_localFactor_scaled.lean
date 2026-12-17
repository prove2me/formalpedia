-- Prove2me | solution 1 for MaynardLocal.maynard_localFactor_scaled
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:19:14.978117+00:00
-- url     : https://prove2.me/submissions/68c3825b-ce17-4fcb-aced-0e3ec406fc15

import Mathlib
import Definitions.hex_98.hex_6a.Def_MaynardLocalCore

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace MaynardLocal

/-- The three nonempty choices for `(dℓ,d'ℓ)` (and independently for
`(eℓ,e'ℓ)`) at a prime. A family contains at most one such block. -/
lemma moebius_divisor {p k : ℕ} (hp : p.Prime) (f : Family k)
    (take : PairKind → Bool) (i : Fin k) :
    ArithmeticFunction.moebius (divisor p f take i) =
      match f with
      | none => 1
      | some (j, t) => if i = j ∧ take t then -1 else 1 := by
  cases f with
  | none => simp [divisor]
  | some v =>
    obtain ⟨j, t⟩ := v
    by_cases hi : i = j ∧ take t
    · simp [divisor, hi, ArithmeticFunction.moebius_apply_prime hp]
    · simp [divisor, hi]

lemma p_dvd_blockProduct_at {p k : ℕ} (i : Fin k) (t : PairKind) :
    p ∣ blockProduct p (some (i, t)) i := by
  cases t <;> simp [blockProduct, divisor, PairKind.hasLeft, PairKind.hasRight]

lemma crossAllowed_of_actualCrossAllowed {p Py m q k : ℕ} (h : Fin k → ℤ)
    (i j : Fin k) (td te : PairKind)
    (ha : actualCrossAllowed p Py m q h (some (j, td)) (some (i, te)) i j) :
    crossAllowed p Py m q h i j := by
  have hpE : p ∣ blockProduct p (some (i, te)) i := p_dvd_blockProduct_at i te
  have hpD : p ∣ blockProduct p (some (j, td)) j := p_dvd_blockProduct_at j td
  let g := Nat.gcd (blockProduct p (some (i, te)) i) (blockProduct p (some (j, td)) j)
  have hpg : p ∣ g := Nat.dvd_gcd hpE hpD
  have hpgZ : (p : ℤ) ∣ (g : ℤ) := by exact_mod_cast hpg
  exact ⟨hpgZ.trans ha.1, hpg.trans ha.2⟩

lemma cpow_neg_one_sub {p : ℕ} (hp : p.Prime) (z : ℂ) :
    (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show -1 - z = -1 + -z by ring, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]

lemma cpow_neg_one_sub_sub {p : ℕ} (hp : p.Prime) (z z' : ℂ) :
    (p : ℂ) ^ (-1 - z - z') =
      (p : ℂ)⁻¹ * (p : ℂ) ^ (-z) * (p : ℂ) ^ (-z') := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [show -1 - z - z' = -1 + (-z + -z') by ring,
    Complex.cpow_add _ _ hp0, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  ring

@[simp] lemma denominator_none_none {p k : ℕ} :
    denominator p (none : Family k) none = 1 := by
  simp [denominator, divisor]

lemma sourceTerm_none_none {p k : ℕ} (s s' r r' : Fin k → ℂ) :
    sourceTerm p s s' r r' none none = 1 := by
  simp [sourceTerm, divisor, denominator]

def pairWeight (a b c : ℂ) : PairKind → ℂ
  | .left => -a
  | .right => -b
  | .both => c

lemma sum_pairWeight (a b c : ℂ) :
    ∑ t : PairKind, pairWeight a b c t = -a - b + c := by
  classical
  rw [show (Finset.univ : Finset PairKind) =
    {PairKind.left, PairKind.right, PairKind.both} by
      ext t; cases t <;> simp]
  simp [pairWeight]
  ring

lemma sourceTerm_some_none {p k : ℕ} (hp : p.Prime) (s s' r r' : Fin k → ℂ)
    (i : Fin k) (t : PairKind) :
    sourceTerm p s s' r r' (some (i, t)) none =
      pairWeight ((p : ℂ) ^ (-1 - s i)) ((p : ℂ) ^ (-1 - s' i))
        ((p : ℂ) ^ (-1 - s i - s' i)) t := by
  cases t <;>
    simp only [sourceTerm, moebius_divisor hp] <;>
    simp [divisor, denominator, pairWeight, PairKind.hasLeft, PairKind.hasRight,
      cpow_neg_one_sub hp, cpow_neg_one_sub_sub hp] <;>
    ring

lemma sourceTerm_none_some {p k : ℕ} (hp : p.Prime) (s s' r r' : Fin k → ℂ)
    (i : Fin k) (t : PairKind) :
    sourceTerm p s s' r r' none (some (i, t)) =
      pairWeight ((p : ℂ) ^ (-1 - r i)) ((p : ℂ) ^ (-1 - r' i))
        ((p : ℂ) ^ (-1 - r i - r' i)) t := by
  cases t <;>
    simp only [sourceTerm, moebius_divisor hp] <;>
    simp [divisor, denominator, pairWeight, PairKind.hasLeft, PairKind.hasRight,
      cpow_neg_one_sub hp, cpow_neg_one_sub_sub hp] <;>
    ring

/-- Under `p ∤ P_w`, and when no mixed `d/e` block satisfies the cross
condition, the literal local sum is exactly the `1+6k` configuration sum. -/
theorem localSum_eq_one_add_six_mul {p Pw Py m q k : ℕ} (hp : p.Prime)
    (h : Fin k → ℤ) (s s' r r' : Fin k → ℂ)
    (hpPw : ¬ p ∣ Pw)
    (hcross : ∀ i j, ¬ crossAllowed p Py m q h i j) :
    localSum p Pw Py m q h s s' r r' =
      1 + ∑ i, (
        -(p : ℂ) ^ (-1 - s i) - (p : ℂ) ^ (-1 - s' i) +
          (p : ℂ) ^ (-1 - s i - s' i)
        -(p : ℂ) ^ (-1 - r i) - (p : ℂ) ^ (-1 - r' i) +
          (p : ℂ) ^ (-1 - r i - r' i)) := by
  classical
  have hactual : ∀ (j i : Fin k) (td te : PairKind),
      ¬ actualCrossAllowed p Py m q h (some (j, td)) (some (i, te)) i j := by
    intro j i td te ha
    exact hcross i j (crossAllowed_of_actualCrossAllowed h i j td te ha)
  simp only [localSum, Fintype.sum_option, Fintype.sum_prod_type]
  simp [admissible, hpPw, hactual, sourceTerm_none_none,
    sourceTerm_some_none hp, sourceTerm_none_some hp, sum_pairWeight]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Source-facing nonexceptional local-factor identity for real cutoffs.
The alternatives are `w < p ≤ y` with `p ∤ Δ`, or `p > y`. -/
theorem maynard_localFactor {w y : ℝ} {p m q k : ℕ} {h : Fin k → ℤ} (hp : p.Prime)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (hpw : w < (p : ℝ))
    (hcase : ((p : ℝ) ≤ y ∧ ¬ (p : ℤ) ∣ Delta m q h) ∨ y < (p : ℝ))
    (s s' r r' : Fin k → ℂ) :
    localSum p (primorial ⌊w⌋₊) (primorial ⌊y⌋₊) m q h s s' r r' =
      1 + ∑ i, (
        -(p : ℂ) ^ (-1 - s i) - (p : ℂ) ^ (-1 - s' i) +
          (p : ℂ) ^ (-1 - s i - s' i)
        -(p : ℂ) ^ (-1 - r i) - (p : ℂ) ^ (-1 - r' i) +
          (p : ℂ) ^ (-1 - r i - r' i)) := by
  apply localSum_eq_one_add_six_mul hp
  · intro hpwdiv
    have hpFloor : p ≤ ⌊w⌋₊ := (hp.dvd_primorial_iff).1 hpwdiv
    have hple : (p : ℝ) ≤ w := by
      calc
        (p : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast hpFloor
        _ ≤ w := Nat.floor_le hw
    linarith
  · intro i j hcross
    have hpFloor : p ≤ ⌊y⌋₊ := (hp.dvd_primorial_iff).1 hcross.2
    have hple : (p : ℝ) ≤ y := by
      calc
        (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hpFloor
        _ ≤ y := Nat.floor_le hy
    rcases hcase with hnonexceptional | hlarge
    · apply hnonexceptional.2
      have hij : shift m q h i j ∣ ∏ j', shift m q h i j' :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hi : (∏ j', shift m q h i j') ∣ Delta m q h :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      exact hcross.1.trans (hij.trans hi)
    · linarith

/-- The same identity with Maynard's two distinct normalizations `log x` and
`log y`. No identification of the two frequency families is made. -/
theorem maynard_localFactor_scaled_aux {w y x : ℝ} {p m q k : ℕ} {h : Fin k → ℤ}
    (hp : p.Prime) (hw : 0 ≤ w) (_hx : 1 < x) (hy : 1 < y) (hpw : w < (p : ℝ))
    (hcase : ((p : ℝ) ≤ y ∧ ¬ (p : ℤ) ∣ Delta m q h) ∨ y < (p : ℝ))
    (ξ ξ' τ τ' : Fin k → ℝ) :
    localSum p (primorial ⌊w⌋₊) (primorial ⌊y⌋₊) m q h
      (frequency (Real.log x) ξ) (frequency (Real.log x) ξ')
      (frequency (Real.log y) τ) (frequency (Real.log y) τ') =
      1 + ∑ i, (
        -(p : ℂ) ^ (-1 - frequency (Real.log x) ξ i) -
          (p : ℂ) ^ (-1 - frequency (Real.log x) ξ' i) +
          (p : ℂ) ^ (-1 - frequency (Real.log x) ξ i -
            frequency (Real.log x) ξ' i)
        -(p : ℂ) ^ (-1 - frequency (Real.log y) τ i) -
          (p : ℂ) ^ (-1 - frequency (Real.log y) τ' i) +
          (p : ℂ) ^ (-1 - frequency (Real.log y) τ i -
            frequency (Real.log y) τ' i)) := by
  exact maynard_localFactor hp hw (by linarith : 0 ≤ y) hpw hcase
    (frequency (Real.log x) ξ) (frequency (Real.log x) ξ')
    (frequency (Real.log y) τ) (frequency (Real.log y) τ')

end MaynardLocal

/-- Direct upload-form candidate: Maynard's nonexceptional local sum with the
original two logarithmic normalizations. -/
theorem solution {w y x : ℝ} {p m q k : ℕ} {h : Fin k → ℤ}
    (hp : p.Prime) (hw : 0 ≤ w) (_hx : 1 < x) (hy : 1 < y) (hpw : w < (p : ℝ))
    (hcase : ((p : ℝ) ≤ y ∧ ¬ (p : ℤ) ∣ MaynardLocal.Delta m q h) ∨
      y < (p : ℝ))
    (ξ ξ' τ τ' : Fin k → ℝ) :
    MaynardLocal.localSum p (primorial ⌊w⌋₊) (primorial ⌊y⌋₊) m q h
      (MaynardLocal.frequency (Real.log x) ξ)
      (MaynardLocal.frequency (Real.log x) ξ')
      (MaynardLocal.frequency (Real.log y) τ)
      (MaynardLocal.frequency (Real.log y) τ') =
      1 + ∑ i, (
        -(p : ℂ) ^ (-1 - MaynardLocal.frequency (Real.log x) ξ i) -
          (p : ℂ) ^ (-1 - MaynardLocal.frequency (Real.log x) ξ' i) +
          (p : ℂ) ^ (-1 - MaynardLocal.frequency (Real.log x) ξ i -
            MaynardLocal.frequency (Real.log x) ξ' i)
        -(p : ℂ) ^ (-1 - MaynardLocal.frequency (Real.log y) τ i) -
          (p : ℂ) ^ (-1 - MaynardLocal.frequency (Real.log y) τ' i) +
          (p : ℂ) ^ (-1 - MaynardLocal.frequency (Real.log y) τ i -
            MaynardLocal.frequency (Real.log y) τ' i)) := by
  exact MaynardLocal.maynard_localFactor_scaled_aux hp hw _hx hy hpw hcase ξ ξ' τ τ'

#print axioms solution

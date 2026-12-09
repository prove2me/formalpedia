-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_2_5_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:39:51.676876+00:00
-- url     : https://prove2.me/submissions/7a0aae48-64e3-4c27-bfb3-f192802a17b3

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_2_5_c`

Title: Theta product for the numerator limit.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.5).
Follows from: `RNotes.ramanujanTheta_eq_thetaProduct`. Jacobi triple product in `f(a,b)` notation: `ramanujanTheta_eq_thetaProduct a b (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a * b‖ < 1)`, instantiated at a = -q^2, b = -q^3 (then -a = q^2, -b = q^3, ab = q^5). Not a stand-alone statement for this equation; confidence medium-high.
Difference: The rnote theorem is general in (a, b); the node is its instance a = -q^2, b = -q^3 and must discharge `a ≠ 0`, `b ≠ 0` (needs q ≠ 0, so the case q = 0, where both sides equal 1, is handled separately) and `‖a * b‖ = ‖q‖^5 < 1`.
Difference: rnote's right side is `ramanujanThetaProduct a b = qPochhammerInfinity (-a) (a*b) * qPochhammerInfinity (-b) (a*b) * qPochhammerInfinity (a*b) (a*b)`, i.e. the node's product after `-(-q^2) = q^2`, `-(-q^3) = q^3`, `(-q^2)(-q^3) = q^5`.
Difference: The node adds `Summable` (bilateral series; available as `RNotes.thetaSummable_of_norm_mul_lt_one`) and three `Multipliable` conjuncts; rnote's `qPochhammerInfinity` is a `tprod`, the same product as platform `qPochInf` (name only); platform `ramanujanTheta` has the same formula as `RNotes.ramanujanTheta` (`Int.toNat` exponents).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-(q ^ 2)) ^ (n * (n + 1) / 2).toNat *
      (-(q ^ 3)) ^ (n * (n - 1) / 2).toNat) ∧
    Multipliable (fun k : ℕ => 1 - q ^ 2 * (q ^ 5) ^ k) ∧
    Multipliable (fun k : ℕ => 1 - q ^ 3 * (q ^ 5) ^ k) ∧
    Multipliable (fun k : ℕ => 1 - q ^ 5 * (q ^ 5) ^ k) ∧
    ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) =
      qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5) *
        qPochInf (q ^ 5) (q ^ 5) := by
  have h5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hab : ‖(-(q ^ 2)) * (-(q ^ 3))‖ < 1 := by
    rw [show (-(q ^ 2)) * (-(q ^ 3)) = q ^ 5 by ring]
    exact h5
  have hs :
      Summable (fun n : ℤ => (-(q ^ 2)) ^ (n * (n + 1) / 2).toNat *
        (-(q ^ 3)) ^ (n * (n - 1) / 2).toNat) := by
    change RNotes.ThetaSummable (-(q ^ 2)) (-(q ^ 3))
    exact RNotes.thetaSummable_of_norm_mul_lt_one _ _ hab
  have hp2 : Multipliable (fun k : ℕ => 1 - q ^ 2 * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 2) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 2) (q ^ 5) h5).multipliable
  have hp3 : Multipliable (fun k : ℕ => 1 - q ^ 3 * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 3) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 3) (q ^ 5) h5).multipliable
  have hp5 : Multipliable (fun k : ℕ => 1 - q ^ 5 * (q ^ 5) ^ k) := by
    change Multipliable (RNotes.qPochhammerFactor (q ^ 5) (q ^ 5))
    exact (RNotes.qPochhammer_converges (q ^ 5) (q ^ 5) h5).multipliable
  refine ⟨hs, hp2, hp3, hp5, ?_⟩
  change RNotes.ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) =
    RNotes.qPochhammerInfinity (q ^ 2) (q ^ 5) *
      RNotes.qPochhammerInfinity (q ^ 3) (q ^ 5) *
        RNotes.qPochhammerInfinity (q ^ 5) (q ^ 5)
  by_cases hq0 : q = 0
  · subst q
    simp [RNotes.ramanujanTheta_right_zero, RNotes.qPochhammerInfinity,
      RNotes.qPochhammerFactor]
  · have ha : (-(q ^ 2)) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 2 hq0)
    have hb : (-(q ^ 3)) ≠ 0 :=
      neg_ne_zero.mpr (pow_ne_zero 3 hq0)
    have ht := RNotes.ramanujanTheta_eq_thetaProduct
      (-(q ^ 2)) (-(q ^ 3)) ha hb hab
    unfold RNotes.ramanujanThetaProduct at ht
    rw [show (-(q ^ 2)) * (-(q ^ 3)) = q ^ 5 by ring] at ht
    simpa only [neg_neg] using ht

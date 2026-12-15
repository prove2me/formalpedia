-- Prove2me | Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
-- name    : Young_Carleson_ENorm
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:25:29.083585+00:00
-- url     : https://prove2.me/theorems/01e88369-1f62-51ce-a42e-12215f773ea5
-- title:
--   Carleson project: ENorm
-- statement:
--   Definitions and instances from the Carleson formalisation project (https://github.com/fpvandoorn/carleson, Apache 2.0, commit d72f761), file `ENorm`, vendored as a dependency of Young's convolution inequality.
--
--   This bundle declares:
--
--   - `ENormedAddCommSubMonoid.sub_add_cancel_of_enorm_le`: An enormed monoid is an additive monoid endowed with a continuous enorm. Note: not sure if this is the "right" class to add to Mathlib.
--   - `ENormedSpace.noConfusion`: An enormed space is an additive monoid endowed with a continuous enorm. Note: not sure if this is the "right" class to add to Mathlib.
--   - `ENormedSpace.enormSMulClass`
--   - `instENormedSpaceENNReal`
--   - `instENormedSpaceNNReal`
--   - `instENormedSpaceOfNormedSpaceReal`
--   - `MeasureTheory.instContinuousConstSMulNNRealENNReal_young`
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/ENorm.lean

import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic

section

-- Upstreaming status: can be upstreamed/being worked on
-- Many remaining declarations require PRing a new enorm class to mathlib first,
-- i.e. are not a good first target.

noncomputable section

open ENNReal NNReal Function Set

variable {α α' E E₁ E₂ : Type*}





-- TODO appropriate generality (ENormedDivisionSemiring?), for ℝ≥0 it is already there
-- @[simp] lemma enorm_inv'' {a : ℝ≥0} (ha : a ≠ 0): ‖a⁻¹‖ₑ = ‖a‖ₑ⁻¹ := by
--   simp_rw [enorm_NNReal, coe_inv ha]

/-- An enormed monoid is an additive monoid endowed with a continuous enorm.
Note: not sure if this is the "right" class to add to Mathlib. -/
class ENormedAddCommSubMonoid (E : Type*) [TopologicalSpace E] extends ENormedAddCommMonoid E, Sub E where
  sub_add_cancel_of_enorm_le : ∀ ⦃x y : E⦄, ‖y‖ₑ ≤ ‖x‖ₑ → x - y + y = x
  add_right_cancel_of_enorm_lt_top : ∀ ⦃x : E⦄, ‖x‖ₑ < ⊤ → ∀ {y z : E}, y + x = z + x → y = z
  esub_self : ∀ x : E, x - x = 0

/-- An enormed space is an additive monoid endowed with a continuous enorm.
Note: not sure if this is the "right" class to add to Mathlib. -/
class ENormedSpace (E : Type*) [TopologicalSpace E] extends ENormedAddCommMonoid E, Module ℝ≥0 E where
  enorm_smul_eq_smul : ∀ (c : ℝ≥0) (x : E), ‖c • x‖ₑ = c • ‖x‖ₑ

instance ENormedSpace.enormSMulClass [TopologicalSpace E] [ENormedSpace E] : ENormSMulClass ℝ≥0 E where
  enorm_smul := ENormedSpace.enorm_smul_eq_smul

export ENormedAddCommSubMonoid
  (sub_add_cancel_of_enorm_le add_right_cancel_of_enorm_lt_top esub_self)
export ENormedSpace (enorm_smul_eq_smul)

-- mathlib has this (in the _root_ namespace), in a less general setting
attribute [simp] ENormedSpace.enorm_smul_eq_smul

instance : ENormedSpace ℝ≥0∞ where
  enorm := id
  enorm_zero := by simp
  enorm_eq_zero := by simp
  -- enorm_neg := by simp
  enorm_add_le := by simp
  add_comm := by simp [add_comm]
  continuous_enorm := continuous_id
  enorm_smul_eq_smul := by simp
  add_smul := fun _ _ _ ↦ Module.add_smul ..
  zero_smul := by simp

instance : ENormedSpace ℝ≥0 where
  enorm := ofNNReal
  enorm_zero := by simp
  add_smul r s x := by
    simp only [smul_eq_mul]
    ring
  zero_smul := by simp
  enorm_eq_zero := by simp
  enorm_add_le := by simp
  add_comm := by simp [add_comm]
  continuous_enorm := by fun_prop
  enorm_smul_eq_smul c x := by simp [ENNReal.smul_def]

instance [NormedAddCommGroup E] [NormedSpace ℝ E] : ENormedSpace E where
  enorm_smul_eq_smul := by
    simp_rw [enorm_eq_nnnorm, ENNReal.smul_def, NNReal.smul_def, nnnorm_smul]; simp

namespace MeasureTheory



section

-- TODO: find better place for this?


end

section ENormedSpace

variable {ε : Type*} [TopologicalSpace ε] [ENormedSpace ε]

-- TODO: this lemma and Mathlib's `enorm_smul` could be unified using a `ENormedDivisionSemiring`
-- typeclass (which includes ENNReal and normed fields like ℝ and ℂ),
-- i.e. assuming 𝕜 is a normed semifield.
-- Investigate if this is worthwhile when upstreaming this to mathlib.
-- Update: change this lemma to prove ENormSMulClass for ENormedSpace's.


instance : ContinuousConstSMul ℝ≥0 ℝ≥0∞ where
  continuous_const_smul t := ENNReal.continuous_const_mul (by simp)

open MeasureTheory

-- TODO: put next to MeasureTheory.eLpNorm_const_smul_le (which perhaps can stay)


-- TODO: put next to eLpNorm_const_smul




-- TODO: put next to eLpNorm_const_smul


-- TODO: put next to eLpNorm_const_smul


-- TODO: put next to the unprimed version; perhaps both should stay


end ENormedSpace

end MeasureTheory



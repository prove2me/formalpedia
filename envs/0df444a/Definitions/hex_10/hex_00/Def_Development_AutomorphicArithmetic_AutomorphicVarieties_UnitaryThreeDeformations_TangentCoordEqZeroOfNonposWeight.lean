-- Prove2me | Definitions.hex_10.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TangentCoordEqZeroOfNonposWeight
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TangentCoordEqZeroOfNonposWeight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:27:42.610972+00:00
-- url     : https://prove2.me/theorems/1000895f-c26f-4d99-bd8a-305d9fd12dd5
-- title:
--   Tangent Coord Eq Zero Of Nonpos Weight
-- statement:
--   Definitions and structural lemmas for Tangent Coord Eq Zero Of Nonpos Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TangentCoordEqZeroOfNonposWeight.lean

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_61.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjugatePreservesWeightFiltration
import Definitions.hex_9b.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_Origin
import Definitions.hex_af.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjPushMat
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
theorem coeff_single_mul {O σ : Type} [CommRing O] (f g : MvPowerSeries σ O) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single i 1) g +
        MvPowerSeries.coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.antidiagonal_succ]
  simp
noncomputable def tan0 {O σ : Type} [CommRing O] [Fintype σ] (d : σ → O) :
    MvPowerSeries σ O →ₐ[O] DualNumber O where
  toFun f := TrivSqZeroExt.inl (MvPowerSeries.constantCoeff f) +
    TrivSqZeroExt.inr (∑ i, MvPowerSeries.coeff (Finsupp.single i 1) f * d i)
  map_one' := by
    classical
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [MvPowerSeries.coeff_one]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, add_zero, coeff_single_mul,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  map_zero' := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [add_mul, Finset.sum_add_distrib]
  commutes' a := by
    classical
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [MvPowerSeries.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [MvPowerSeries.algebraMap_apply, TrivSqZeroExt.algebraMap_eq_inl, MvPowerSeries.coeff_C]



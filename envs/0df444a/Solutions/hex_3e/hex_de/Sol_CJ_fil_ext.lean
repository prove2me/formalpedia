-- Prove2me | solution 1 for CJ.fil_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:06:09.127522+00:00
-- url     : https://prove2.me/submissions/9222c1b7-4603-4d15-8a20-6c37a2c39bfb

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_db.hex_29.Thm_CJ_extS_range
import Theorems.hex_0d.hex_0d.Thm_PI_CoefExt_coefEquiv_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
open Formalism.WeaklyAdmissibleFiltrations
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
    [Algebra LL LL'] [IsScalarTower Qp LL LL'] {k : ℕ}
namespace CJ
theorem _root_.solution (a : ℤ) :
    (extS LL' (FilV PD (LL := LL) (V := Fin k → LL) a)).map ((EE (Qp := Qp) (LL := LL) (LL' := LL') (k := k) BdR :
        _ ≃ₗ[LL'] _) : _ →ₗ[LL'] _)
      = FilV PD (LL := LL') (V := Fin k → LL') a := by
  unfold FilV
  rw [extS_range, ← LinearMap.range_comp]
  have hc : ((EE (Qp := Qp) (LL := LL) (LL' := LL') (k := k) BdR : _ ≃ₗ[LL'] _) : _ →ₗ[LL'] _) ∘ₗ
        (AlgebraTensorModule.map (LinearMap.id : (Fin k → LL) →ₗ[LL] _)
          ((PD.Fil a).restrictScalars Qp).subtype).baseChange LL'
      = AlgebraTensorModule.map (LinearMap.id : (Fin k → LL') →ₗ[LL'] _) ((PD.Fil a).restrictScalars Qp).subtype ∘ₗ
          ((EE (Qp := Qp) (LL := LL) (LL' := LL') (k := k) ((PD.Fil a).restrictScalars Qp) :
            _ ≃ₗ[LL'] _) : _ →ₗ[LL'] _) := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]
    | tmul c y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz =>
        simp only [LinearMap.comp_apply, tmul_add, map_add] at hy hz ⊢; rw [hy, hz]
      | tmul v b =>
        simp [LinearMap.baseChange_tmul, AlgebraTensorModule.map_tmul, PI.CoefExt.coefEquiv_tmul]
  rw [hc, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
end CJ

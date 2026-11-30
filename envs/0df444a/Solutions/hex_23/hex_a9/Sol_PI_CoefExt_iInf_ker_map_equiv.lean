-- Prove2me | solution 1 for PI.CoefExt.iInf_ker_map_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:01:48.285253+00:00
-- url     : https://prove2.me/submissions/bb07d785-7d6b-46a9-8a50-8319bc66059c

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
variable {R X Y : Type} [Field R] [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y] {ι : Type}
namespace PI.CoefExt
theorem _root_.solution (e : X ≃ₗ[R] Y) (S : ι → X →ₗ[R] X) (S' : ι → Y →ₗ[R] Y)
    (h : ∀ g x, e (S g x) = S' g (e x)) :
    (⨅ g, LinearMap.ker (S' g - LinearMap.id) : Submodule R Y)
      = (⨅ g, LinearMap.ker (S g - LinearMap.id) : Submodule R X).map (e : X →ₗ[R] Y) := by
  ext y
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine forall_congr' fun g => ?_
  constructor
  · intro hy
    apply e.injective
    rw [h, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hy]
  · intro hy
    have := congrArg e hy
    rwa [h, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
end PI.CoefExt

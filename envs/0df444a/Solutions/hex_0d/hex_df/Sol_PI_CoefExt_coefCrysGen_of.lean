-- Prove2me | solution 1 for PI.CoefExt.coefCrysGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:11:52.571057+00:00
-- url     : https://prove2.me/submissions/b5a8750f-3da8-43b2-bb98-197d3e5d1732

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Theorems.hex_0f.hex_1d.Thm_PI_CoefExt_finrank_fix_coef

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
namespace PI.CoefExt
theorem _root_.solution (hI : InvBaseChange) : Formalism.MainNotions.N.GlobalTheory.CoefCrysGen := by
  intro G _ _ Qp K₀ K _ _ _ _ _ _ _ B BdR _ _ _ _ _ _ _ _ _ _ _ PD LL LL' _ _ _ _ f k M hM
  letI : Algebra LL LL' := f.toRingHom.toAlgebra
  haveI : IsScalarTower Qp LL LL' := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have key := finrank_fix_coef (LL' := LL') (BB := B) hI (fun g => M g)
    (fun g => ((PD.actB g).toAlgHom.toLinearMap).restrictScalars Qp)
  unfold Formalism.WeaklyAdmissibleFiltrations.IsCrys at hM ⊢
  rw [Module.finrank_fin_fun] at hM ⊢
  rw [← hM]
  exact key
end PI.CoefExt

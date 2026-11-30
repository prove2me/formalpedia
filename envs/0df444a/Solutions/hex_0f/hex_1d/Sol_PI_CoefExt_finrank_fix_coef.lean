-- Prove2me | solution 1 for PI.CoefExt.finrank_fix_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:58:51.501928+00:00
-- url     : https://prove2.me/submissions/e9a9878c-7f05-484b-b2cf-223d261e6efe

import Mathlib
import Definitions.hex_c1.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefCrys
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Theorems.hex_8e.hex_6d.Thm_PI_CoefExt_finrank_iInf_ker_equiv
import Theorems.hex_b6.hex_13.Thm_PI_CoefExt_coefEquiv_comm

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
variable {Qp LL LL' BB : Type} [Field Qp] [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
  [Algebra LL LL'] [IsScalarTower Qp LL LL'] [AddCommGroup BB] [Module Qp BB] {k : ℕ}
namespace PI.CoefExt
theorem _root_.solution (hI : InvBaseChange) {G : Type} (M : G → Matrix (Fin k) (Fin k) LL)
    (β : G → BB →ₗ[Qp] BB) :
    Module.finrank LL' (⨅ g, LinearMap.ker (actT ((M g).map (algebraMap LL LL')) (β g) - LinearMap.id) :
        Submodule LL' ((Fin k → LL') ⊗[Qp] BB))
      = Module.finrank LL (⨅ g, LinearMap.ker (actT (M g) (β g) - LinearMap.id) :
        Submodule LL ((Fin k → LL) ⊗[Qp] BB)) := by
  rw [finrank_iInf_ker_equiv coefEquiv (fun g => (actT (M g) (β g)).baseChange LL')
    (fun g => actT ((M g).map (algebraMap LL LL')) (β g)) (fun g x => coefEquiv_comm _ _ x)]
  exact hI LL LL' _ G (fun g => actT (M g) (β g))
end PI.CoefExt

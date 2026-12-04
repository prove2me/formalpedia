-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.dimFormC_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:58.974941+00:00
-- url     : https://prove2.me/submissions/2a70c688-e1d9-4c02-8e18-0a4223f2270f

import Mathlib
import Definitions.hex_f6.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_GammaOneEqProd
import Definitions.hex_6d.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DimFormCOfSteps
import Theorems.hex_3b.hex_9f.Thm_PI_UnitaryDimensionFormula_fibreBound_of
import Theorems.hex_25.hex_84.Thm_PI_UnitaryDimensionFormula_dimFormC_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (hO : OrbitCount) (hT : Transport) (hS : KuStab) (hB : StabBound) (hI : IndexGe) :
    Formalism.L2.SG.KappaOffDiagonal.DimFormC :=
  dimFormC_of (fibreBound_of hO hT hS hB hI)
end PI.UnitaryDimensionFormula

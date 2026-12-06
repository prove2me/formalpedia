-- Prove2me | solution 2 for PI.AprimeInfW.constTest_of_polar_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:56.718373+00:00
-- url     : https://prove2.me/submissions/69fd9589-d5af-460f-b1e7-a20ecee2c93a

import Mathlib
import Definitions.hex_82.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstPush
import Definitions.hex_5f.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DetNZHolds
import Definitions.hex_21.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstY
import Theorems.hex_16.hex_66.Thm_PI_AprimeInfW_frame_independent_at_infinity
import Theorems.hex_96.hex_bb.Thm_PI_AprimeInfW_constTest_of_polar_proper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hP : PolarLoc) (hPr : ProperOrb) : ConstTest :=
  constTest_of_polar_proper hP frame_independent_at_infinity hPr
end PI.AprimeInfW

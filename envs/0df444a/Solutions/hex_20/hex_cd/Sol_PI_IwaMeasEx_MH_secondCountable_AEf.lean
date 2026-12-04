-- Prove2me | solution 1 for PI.IwaMeasEx.MH.secondCountable_AEf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:40:14.785718+00:00
-- url     : https://prove2.me/submissions/906af51e-3751-456a-a148-bddc7e6c3af1

import Definitions.hex_fa.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_CharEqOneOfPreimage
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Theorems.hex_d9.hex_de.Thm_PI_IwaMeasEx_MH_sigmaCompact_AEf
import Theorems.hex_1c.hex_81.Thm_PI_IwaMeasEx_MH_pseudoMetrizable_AEf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.MH
open MeasureTheory Measure Topology Set Filter
open scoped ENNReal NNReal TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.GLOne
variable (I : AutInst)
attribute [local instance] AfT.tAf Nrm.topRing Nrm.t2 Nrm.mAf Nrm.borel_mAf MFI.locallyCompact_AEf
namespace PI.IwaMeasEx.MH
theorem _root_.solution : SecondCountableTopology (AEf I) := by
  haveI := sigmaCompact_AEf I
  haveI := pseudoMetrizable_AEf I
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (AEf I)
  infer_instance
end PI.IwaMeasEx.MH

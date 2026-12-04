-- Prove2me | solution 1 for PI.IwaMeasEx.MH.pseudoMetrizable_AEf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:16:53.11033+00:00
-- url     : https://prove2.me/submissions/d4efa392-3091-4745-9e65-ad35e6197f0e

import Definitions.hex_fa.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_CharEqOneOfPreimage
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Theorems.hex_68.hex_b6.Thm_PI_IwaMeasEx_AfT_hasBasis_nhds_zero_tAf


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
theorem _root_.solution : TopologicalSpace.PseudoMetrizableSpace (AEf I) := by
  letI : UniformSpace (AEf I) := IsTopologicalAddGroup.rightUniformSpace (AEf I)
  haveI : IsUniformAddGroup (AEf I) := isUniformAddGroup_of_addCommGroup
  haveI : (𝓝 (0 : AEf I)).IsCountablyGenerated := (AfT.hasBasis_nhds_zero_tAf I).isCountablyGenerated
  haveI : (uniformity (AEf I)).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.pseudoMetrizableSpace
end PI.IwaMeasEx.MH

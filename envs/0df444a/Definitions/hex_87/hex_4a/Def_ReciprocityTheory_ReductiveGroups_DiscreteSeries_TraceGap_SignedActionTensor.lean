-- Prove2me | Definitions.hex_87.hex_4a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_SignedActionTensor
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:04.196346+00:00
-- url     : https://prove2.me/theorems/874aa7d0-2a92-5304-9187-d2813c3bd684
-- title:
--   Signed Action Tensor
-- statement:
--   Definitions and structural lemmas for Signed Action Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/SignedActionTensor.lean

import Definitions.hex_88.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CoordSpan
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}
section Gen
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
end Gen
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end ReciprocityTheory.ChartRestriction.DS.TRGap



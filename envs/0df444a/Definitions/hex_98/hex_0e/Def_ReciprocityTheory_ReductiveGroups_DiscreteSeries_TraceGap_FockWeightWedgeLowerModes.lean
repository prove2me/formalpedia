-- Prove2me | Definitions.hex_98.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FockWeightWedgeLowerModes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:20:44.848678+00:00
-- url     : https://prove2.me/theorems/980efcba-6d58-500c-b9d2-ef6d848248f7
-- title:
--   Fock Weight Wedge Lower Modes
-- statement:
--   Definitions and structural lemmas for Fock Weight Wedge Lower Modes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FockWeightWedgeLowerModes.lean

import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_68.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_KernelLemma
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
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
end ReciprocityTheory.ChartRestriction.DS.TRGap



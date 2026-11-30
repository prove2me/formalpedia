-- Prove2me | Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:09:23.425995+00:00
-- url     : https://prove2.me/theorems/f54537b1-54fd-5042-9941-9596ed00b451
-- title:
--   Exists Nonzero Physical Highest Weight Vector Tens Fock
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Physical Highest Weight Vector Tens Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ExistsNonzeroPhysicalHighestWeightVectorTensFock.lean

import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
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
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
end ReciprocityTheory.ChartRestriction.DS.TRGap



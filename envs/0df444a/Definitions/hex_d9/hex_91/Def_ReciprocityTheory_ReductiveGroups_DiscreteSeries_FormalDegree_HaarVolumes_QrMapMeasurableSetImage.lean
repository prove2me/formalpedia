-- Prove2me | Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:45:26.562843+00:00
-- url     : https://prove2.me/theorems/d991596e-83c5-4213-b757-493be311c4bd
-- title:
--   Qr Map Measurable Set Image
-- statement:
--   Definitions and structural lemmas for Qr Map Measurable Set Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QrMapMeasurableSetImage.lean

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
end ReciprocityTheory.ChartRestriction.DS



-- Prove2me | Definitions.hex_07.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QRHaar
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QRHaar
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:32:47.276872+00:00
-- url     : https://prove2.me/theorems/071a89de-8e60-5a8d-a1e6-1dad39e26adc
-- title:
--   QRHaar
-- statement:
--   Definitions and structural lemmas for QRHaar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/QRHaar.lean

import Definitions.hex_35.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LeftMulMapEqTransposeConj
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Definitions.hex_fc.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DetNull
import Definitions.hex_b0.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QRHaarA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.QRH
variable {N : ℕ}
end ReciprocityTheory.ChartRestriction.DS



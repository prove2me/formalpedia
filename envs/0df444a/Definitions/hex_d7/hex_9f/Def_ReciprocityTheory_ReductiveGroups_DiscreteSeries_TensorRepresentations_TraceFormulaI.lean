-- Prove2me | Definitions.hex_d7.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaI
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaI
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:57:36.71796+00:00
-- url     : https://prove2.me/theorems/d79fd854-d7f9-50d4-ad17-1ec6073c043b
-- title:
--   Trace Formula I
-- statement:
--   Definitions and structural lemmas for Trace Formula I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaI.lean

import Definitions.hex_06.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end ReciprocityTheory.ChartRestriction.DS



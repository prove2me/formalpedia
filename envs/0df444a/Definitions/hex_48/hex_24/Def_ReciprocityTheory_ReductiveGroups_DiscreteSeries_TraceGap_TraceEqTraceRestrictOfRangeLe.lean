-- Prove2me | Definitions.hex_48.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceEqTraceRestrictOfRangeLe
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceEqTraceRestrictOfRangeLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:42:08.353885+00:00
-- url     : https://prove2.me/theorems/48245491-7667-5529-bbc6-82bfdc20014a
-- title:
--   Trace Eq Trace Restrict Of Range Le
-- statement:
--   Definitions and structural lemmas for Trace Eq Trace Restrict Of Range Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TraceEqTraceRestrictOfRangeLe.lean

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Trace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
section LA
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
end LA
section S4
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
end S4
end ReciprocityTheory.ChartRestriction.DS.TRGap



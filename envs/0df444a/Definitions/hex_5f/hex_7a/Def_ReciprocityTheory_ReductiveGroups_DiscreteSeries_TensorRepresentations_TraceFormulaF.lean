-- Prove2me | Definitions.hex_5f.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaF
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaF
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:55:31.522864+00:00
-- url     : https://prove2.me/theorems/5f7a5730-5087-5604-866d-ac2a2dc49515
-- title:
--   Trace Formula F
-- statement:
--   Definitions and structural lemmas for Trace Formula F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaF.lean

import Definitions.hex_53.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaB
import Definitions.hex_44.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaD
import Definitions.hex_d7.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaE
import Definitions.hex_ca.hex_2a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaG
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
section TR
variable {n : ℕ} {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G} [μ.IsInvInvariant]
end TR
section Core
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end Core
end ReciprocityTheory.ChartRestriction.DS



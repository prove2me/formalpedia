-- Prove2me | Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:44:42.671283+00:00
-- url     : https://prove2.me/theorems/8820a5d7-4d27-5f8d-aecf-2f45cbf4b067
-- title:
--   Tens Fock Inf Phys Sub
-- statement:
--   Definitions and structural lemmas for Tens Fock Inf Phys Sub, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/TensFockInfPhysSub.lean

import Definitions.hex_f8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_WKTensFockGenSub
import Definitions.hex_3f.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DetOneSubEqSumMinors
import Definitions.hex_48.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceEqTraceRestrictOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
section Supp
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
end Supp
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
end ReciprocityTheory.ChartRestriction.DS.TRGap



-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_trivialColumns_du_eq_one_4a81ec03a0f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:50.245406+00:00
-- url     : https://prove2.me/submissions/dad686b3-fa21-4ff1-a86f-db3ca8e2314c

import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution (hT2 : T ≠ 2) (Dst : ℝ) (hD : 0 < Dst) : (baseColumnsAt Tau T Dst hD).du = 1 := by
  unfold ColumnsAtT.du
  rw [trivialColumns_ramified_top Tau T hT2, finrank_top]
  exact (cst.finrank_eq).symm.trans (Module.finrank_self ℂ)
end Formalism.BasicNotions.Examples₂.ND

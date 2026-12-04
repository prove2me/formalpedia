-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.scl_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:49.07307+00:00
-- url     : https://prove2.me/submissions/d1e553bb-6ac2-4660-b246-b7ba2a23cd77

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (a : k) : IsOpen (scl a Λ : Set V) :=
  ho.preimage (f := fun v : V => a⁻¹ • v) (by fun_prop)
end PositivityTheory.ThKEnd.Cusp

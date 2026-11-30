-- Prove2me | solution 1 for LateralTheory.DivDb.CycleCountPf.CycleCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:51:12.213131+00:00
-- url     : https://prove2.me/submissions/d5e8740b-44be-4233-abb6-76f5da49c7df

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCountPf
open LateralTheory.DivDb
namespace LateralTheory.DivDb.CycleCountPf
theorem _root_.solution (h1 : CycSpec) (h2 : FixScal) : CycleCount := by
  intro C _ _ _ N n p y π hp hy hyp hdeg hd
  obtain ⟨l, hl, hr⟩ := h1 C N n p y π hp hy hyp hd
  exact ⟨⟨l, hl, fun j => (hr j).1⟩, h2 C N n p y π l hp hyp hdeg hd hl (fun j => (hr j).2)⟩
end LateralTheory.DivDb.CycleCountPf

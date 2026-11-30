-- Prove2me | solution 1 for N4Code.Y5WeightCond_c3one_low_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:06.68526+00:00
-- url     : https://prove2.me/submissions/2b3401ae-099e-47b9-986d-15f5d3079013

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) :
    Y5WeightCondC3one C 0 w1 w5 w6 ↔ Y5LowCondC3one C w1 w5 w6 := by
  constructor
  · intro h
    rcases h with ⟨_, h1, h2, h3⟩
    exact ⟨h1, by omega, by omega⟩
  · intro h
    rcases h with ⟨h1, h2, h3⟩
    exact ⟨by decide, h1, by omega, by omega⟩
end N4Code

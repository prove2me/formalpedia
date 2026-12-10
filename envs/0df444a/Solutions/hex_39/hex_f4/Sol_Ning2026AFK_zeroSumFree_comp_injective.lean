-- Prove2me | solution 1 for Ning2026AFK.zeroSumFree_comp_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:41:26.01527+00:00
-- url     : https://prove2.me/submissions/ec26824a-f27e-4069-9ed1-812f39b13e36

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib
open Ning2026AFK
theorem solution {iota iota' G : Type*} [AddCommMonoid G]
    {s : iota → G} {e : iota' → iota} (he : Function.Injective e)
    (hs : ZeroSumFree s) : ZeroSumFree (fun i => s (e i)) := by
  intro T hT h
  apply hs (T.map ⟨e, he⟩) (hT.map)
  simpa [Finset.sum_map] using h

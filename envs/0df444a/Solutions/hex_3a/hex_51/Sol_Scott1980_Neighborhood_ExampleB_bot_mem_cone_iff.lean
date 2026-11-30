-- Prove2me | solution 1 for Scott1980.Neighborhood.ExampleB.bot_mem_cone_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:30:28.15655+00:00
-- url     : https://prove2.me/submissions/e31dd1bd-041f-4a0c-ad51-b44434f66e96

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Theorems.hex_e2.hex_d9.Thm_Scott1980_Neighborhood_ExampleB_cone_injective

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.ExampleB
theorem _root_.solution {σ : Str} : B.bot.mem (cone σ) ↔ σ = [] := by
  rw [mem_bot, B_master, ← cone_nil]
  constructor
  · exact cone_injective
  · intro h; rw [h]
end Scott1980.Neighborhood.ExampleB

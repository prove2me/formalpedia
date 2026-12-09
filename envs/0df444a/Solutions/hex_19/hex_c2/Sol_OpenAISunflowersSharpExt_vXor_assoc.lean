-- Prove2me | solution 1 for OpenAISunflowersSharpExt.vXor_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:04:43.047272+00:00
-- url     : https://prove2.me/submissions/f9042e04-7750-4af7-856a-548fba35ba5a

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_92.hex_ea.Thm_OpenAISunflowersSharpExt_bool_xor_assoc

open OpenAISunflowersSharpExt

theorem solution {b : Nat} (u v w : Vec2 b) :
    vXor (vXor u v) w = vXor u (vXor v w) := by
  funext i; exact bool_xor_assoc (u i) (v i) (w i)

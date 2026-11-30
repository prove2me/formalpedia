-- Prove2me | solution 1 for N4Code.count_replace_0_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:35.805826+00:00
-- url     : https://prove2.me/submissions/02f3ee3b-30d8-4f05-8b33-52d08fe47b84

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (s' : Column) (h0 : C t = col0)
    (hs : colVal s' ≠ 0) : count (replaceColumn C t s') (colVal s') = count C (colVal s') + 1 := by
  exact count_replace_inc C t s' (colVal s')
    (by rw [h0]; intro h; exact hs (h.symm.trans (by decide : colVal col0 = 0)))
    rfl
end N4Code

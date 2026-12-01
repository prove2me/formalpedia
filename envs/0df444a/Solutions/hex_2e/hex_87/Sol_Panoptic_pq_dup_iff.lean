-- Prove2me | solution 1 for Panoptic.pq_dup_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:55.660892+00:00
-- url     : https://prove2.me/submissions/bb01a5e6-266e-472a-aaf4-b2d3d82ac125

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Theorems.hex_f4.hex_20.Thm_Panoptic_pq_def

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s v : ℝ) (n fp fn : ℕ) (hd : 0 < den n fp fn) :
    pq s n fp fn < pq (s + v) (n + 1) fp fn ↔ pq s n fp fn < v := by
  have hd1 : (0 : ℝ) < den n fp fn + 1 := by linarith
  have hden : den (n + 1) fp fn = den n fp fn + 1 := by
    unfold den; push_cast; ring
  rw [pq_def, pq_def, hden]
  rw [div_lt_div_iff₀ hd hd1, div_lt_iff₀ hd]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
end Panoptic

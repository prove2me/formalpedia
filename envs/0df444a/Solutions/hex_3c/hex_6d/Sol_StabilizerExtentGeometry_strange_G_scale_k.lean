-- Prove2me | solution 1 for StabilizerExtentGeometry.strange_G_scale_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:07:19.95385+00:00
-- url     : https://prove2.me/submissions/b2138dc3-c577-443a-a760-571c6a4fe1e6

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_66.hex_92.Thm_StabilizerExtentGeometry_pow_succ_mul

open StabilizerExtentGeometry

theorem solution (n k : Nat) (hn : 1 ≤ n) (hk : k ≤ 2 * (n - 1)) :
    2 * G_strange (n - 1) k = G_strange n k := by
  unfold G_strange
  split
  · next hev =>
    rw [pow_succ_mul 2 n hn]
    ac_rfl
  · next hodd =>
    have hn1 : 1 ≤ n - 1 := by omega
    rw [pow_succ_mul 2 (n - 1) hn1]
    ac_rfl

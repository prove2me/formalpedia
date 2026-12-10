-- Prove2me | solution 1 for Cycbp.PP_adj_iff
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T23:04:35.381304+00:00
-- url     : https://prove2.me/submissions/ae954f75-64d8-4bb6-a608-056388ff7a8f

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_2e.hex_69.Thm_Cycbp_signed_diff
import Theorems.hex_40.hex_07.Thm_Cycbp_PP_of_inSig

open Cycbp
open SimpleGraph

/-- **Theorem "paths, every round".** For odd `k ≥ 5`, `n ≥ 2b`, `i ≥ 2` and `x < y`: `xy` is an edge
of `P_n^i` iff `b^i − (y − x) ∈ Σ`. -/
theorem solution {k n : ℕ} (hk5 : 5 ≤ k) (hodd : k % 2 = 1) (hn : 2 * (k - 1) ≤ n)
    {i : ℕ} (hi : 2 ≤ i) {x y : Fin n} (hxy : x.val < y.val) :
    (PP k n i).Adj x y ↔ InSig k (((k : ℤ) - 1) ^ i - ((y.val : ℤ) - x.val)) :=
  ⟨signed_diff hk5 i (by omega) x y, PP_of_inSig hk5 hodd hn hi hxy⟩

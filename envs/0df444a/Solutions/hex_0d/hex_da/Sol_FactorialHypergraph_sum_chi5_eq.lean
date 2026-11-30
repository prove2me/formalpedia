-- Prove2me | solution 1 for FactorialHypergraph.sum_chi5_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:25.101871+00:00
-- url     : https://prove2.me/submissions/3e44fef1-4ff5-45bc-8a77-3a73d0924716

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_98.hex_74.Thm_FactorialHypergraph_chi5_congr

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, chi5 n = if N % 5 = 1 then 1 else if N % 5 = 3 then -1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h : chi5 (N + 1) = chi5 ((N + 1) % 5) := chi5_congr (by omega)
    have h5 : N % 5 = 0 ∨ N % 5 = 1 ∨ N % 5 = 2 ∨ N % 5 = 3 ∨ N % 5 = 4 := by omega
    rcases h5 with h5 | h5 | h5 | h5 | h5 <;>
      · have hs : (N + 1) % 5 = (N % 5 + 1) % 5 := by omega
        rw [h, hs, h5]
        norm_num [chi5]
        try omega
end FactorialHypergraph

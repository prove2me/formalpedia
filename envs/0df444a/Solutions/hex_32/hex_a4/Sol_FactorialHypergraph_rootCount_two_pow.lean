-- Prove2me | solution 1 for FactorialHypergraph.rootCount_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:38.704118+00:00
-- url     : https://prove2.me/submissions/8a61a9c7-212e-4728-af8b-4a10e5416773

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_a3.hex_e9.Thm_FactorialHypergraph_two_not_dvd_fq


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {e : ℕ} (he : 1 ≤ e) : rootCount (2 ^ e) = 0 := by
  classical
  unfold rootCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ hcon
  exact two_not_dvd_fq a (dvd_trans (dvd_pow_self 2 (by omega)) hcon)
end FactorialHypergraph

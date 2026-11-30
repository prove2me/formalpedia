-- Prove2me | solution 1 for FactorialHypergraph.piCard_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:02:18.104831+00:00
-- url     : https://prove2.me/submissions/57eeaee7-c0bb-4111-bcda-71f9562e0a11

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {a b : ℕ} (hab : a ≤ b) : piCard a ≤ piCard b := by
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩
end FactorialHypergraph

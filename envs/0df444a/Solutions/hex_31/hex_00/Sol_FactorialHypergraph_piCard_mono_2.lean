-- Prove2me | solution 2 for FactorialHypergraph.piCard_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:52:09.056542+00:00
-- url     : https://prove2.me/submissions/ddfa8296-46d1-4318-ab0a-f5d29d587a99

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution {a b : ℕ} (hab : a ≤ b) : piCard a ≤ piCard b := by
  unfold piCard
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩


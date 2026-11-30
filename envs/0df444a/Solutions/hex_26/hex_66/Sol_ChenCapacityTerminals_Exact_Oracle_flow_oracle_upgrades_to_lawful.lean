-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.flow_oracle_upgrades_to_lawful
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:11.115599+00:00
-- url     : https://prove2.me/submissions/9e2b3a54-39c9-4ab8-b913-3337d3f41725

import Theorems.hex_84.hex_73.Thm_ChenCapacityTerminals_Exact_Oracle_residual_flow_cut_answer

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (F : ExactQuery → List ℝ)
    -- F returns, on every valid query, a maximum flow indexed by arc positions
    (hF : ∀ Q : ExactQuery, Q.Valid →
      (F Q).length = Q.graph.arcs.length ∧
      (∀ i < Q.graph.arcs.length,
        0 ≤ (F Q).getD i 0 ∧ (F Q).getD i 0 ≤ Q.graph.arcs[i]!.capacity) ∧
      (∀ v ∈ Q.graph.vertices, v ≠ Q.source → v ≠ Q.sink →
        divergence Q.graph (fun i => (F Q).getD i 0) v = 0) ∧
      ∃ X, PairSide Q.graph Q.source Q.sink X ∧
        divergence Q.graph (fun i => (F Q).getD i 0) Q.source = cut Q.graph X) :
    -- then attaching the residual-reachability shore gives a lawful exact oracle with the same flows
    ∃ O : ExactQuery → ExactAnswer, LawfulExactOracle O ∧ ∀ Q, (O Q).flow = F Q := by
  classical
  have key : ∀ Q : ExactQuery, Q.Valid → ∃ Z : Finset ℕ,
      FlowCutAnswer Q.graph Q.source Q.sink (fun i => (F Q).getD i 0) Z := by
    intro Q hQ
    obtain ⟨hGV, hs, ht, hst⟩ := hQ
    obtain ⟨-, hb, hc, hmax⟩ := hF Q ⟨hGV, hs, ht, hst⟩
    obtain ⟨Z, -, hZ, -⟩ := Oracle.residual_flow_cut_answer Q.graph hGV Q.source Q.sink hs ht hst
      (fun i => (F Q).getD i 0) hb hc hmax
    exact ⟨Z, hZ⟩
  refine ⟨fun Q => if h : Q.Valid then ⟨F Q, (key Q h).choose⟩ else ⟨F Q, ∅⟩, ?_, ?_⟩
  · intro Q hQ
    simp only [dif_pos hQ]
    exact ⟨(hF Q hQ).1, (key Q hQ).choose_spec⟩
  · intro Q
    by_cases h : Q.Valid
    · simp only [dif_pos h]
    · simp only [dif_neg h]

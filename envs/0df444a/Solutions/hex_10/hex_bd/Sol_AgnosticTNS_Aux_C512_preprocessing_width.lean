-- Prove2me | solution 1 for AgnosticTNS.Aux.C512.preprocessing_width
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:13:59.310529+00:00
-- url     : https://prove2.me/submissions/1e8beb1c-b257-430d-ac8e-36f0c732d594

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Theorems.hex_87.hex_5c.Thm_AgnosticTNS_Aux_MS_contraction_seq_of_line_graph_td
import Theorems.hex_0f.hex_58.Thm_AgnosticTNS_Aux_L511_lemma_5_11
open Classical
open AgnosticTNS.Supplement

theorem solution {n : ℕ} {ι : Type} [Fintype ι] (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Sym2 (Fin n))) (k : ℕ)
    (hk : k ≤ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)})
    (hsub : ∀ i, B i ⊆ G.edgeFinset)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i)
    (hadj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i)
    (hconn : ∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ (2 * k + 1) + 1) :
    k ≤ 2 * cc G ∧
    ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps ≤ 4 * cc G + 1 := by
  have h2 := (AgnosticTNS.Aux.L511.lemma_5_11 G hG).2
  have hk2 : k ≤ 2 * cc G := le_trans hk h2
  refine ⟨hk2, ?_⟩
  obtain ⟨steps, hs, hc⟩ := AgnosticTNS.Aux.MS.contraction_seq_of_line_graph_td G T hT B (2 * k + 1)
    hsub hcov hadj hconn hwidth
  exact ⟨steps, hs, by omega⟩

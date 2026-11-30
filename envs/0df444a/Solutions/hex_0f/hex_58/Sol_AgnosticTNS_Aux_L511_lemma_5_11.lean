-- Prove2me | solution 1 for AgnosticTNS.Aux.L511.lemma_5_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:08:30.205011+00:00
-- url     : https://prove2.me/submissions/6fa45406-b8c9-4ae0-af81-d41ad1c36345

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Theorems.hex_87.hex_5c.Thm_AgnosticTNS_Aux_MS_contraction_seq_of_line_graph_td
import Theorems.hex_81.hex_e7.Thm_AgnosticTNS_Aux_MT_line_graph_td_of_contraction_seq
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.L511pf

theorem trivial_td {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeFinset.card ∈ {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} := by
  refine ⟨Unit, inferInstance, ⊥, fun _ => G.edgeFinset, SimpleGraph.IsTree.of_subsingleton,
    fun _ => le_rfl, fun e he => ⟨(), he⟩, fun e₁ h₁ e₂ h₂ _ => ⟨(), h₁, h₂⟩, ?_,
    fun _ => Nat.le_succ _⟩
  intro e he
  have : {i : Unit | e ∈ G.edgeFinset} = Set.univ := by ext; simpa using he
  rw [this]
  have : Nonempty (Set.univ : Set Unit) := ⟨⟨(), trivial⟩⟩
  exact SimpleGraph.Connected.mk (fun _ _ => SimpleGraph.Reachable.of_subsingleton)

end AgnosticTNS.Aux.L511pf

open AgnosticTNS.Aux.L511pf in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    cc G ≤ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ∧
    sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ≤ 2 * cc G := by
  have hseq : ∀ k, (∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)) →
      ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps ≤ k := by
    rintro k ⟨ι, inst, T, B, hT, hsub, hcov, hadj, hconn, hw⟩
    exact @AgnosticTNS.Aux.MS.contraction_seq_of_line_graph_td n ι inst G T hT B k
      hsub hcov hadj hconn hw
  constructor
  · apply le_csInf ⟨_, trivial_td G⟩
    intro k hk
    obtain ⟨steps, hs, hc⟩ := hseq k hk
    exact le_trans (Nat.sInf_le ⟨steps, hs, rfl⟩) hc
  · have hne : {c | ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps = c}.Nonempty := by
      obtain ⟨steps, hs, -⟩ := hseq _ (trivial_td G)
      exact ⟨_, steps, hs, rfl⟩
    obtain ⟨steps, hs, hc⟩ := Nat.sInf_mem hne
    obtain ⟨ι, inst, T, B, h⟩ :=
      AgnosticTNS.Aux.MT.line_graph_td_of_contraction_seq G hG steps hs
    apply Nat.sInf_le
    refine ⟨ι, inst, T, B, ?_⟩
    have hcc : cc G = contrComplexity G steps := by unfold cc; exact hc.symm
    rw [hcc]
    exact h

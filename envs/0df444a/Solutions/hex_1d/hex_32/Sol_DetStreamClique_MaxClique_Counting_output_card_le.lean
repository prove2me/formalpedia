-- Prove2me | solution 1 for DetStreamClique.MaxClique.Counting.output_card_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:19:17.006071+00:00
-- url     : https://prove2.me/submissions/a8e01b70-c1d8-43f7-b563-d03f32558c09

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DetStreamClique_MaxClique_HardInstance

open scoped Classical BigOperators

namespace DetStreamClique.MaxClique.Aux_F3

theorem alice_adj {n ℓ k : ℕ} {B : BlockSystem n ℓ k} (G : Graph n) (A : Tuple B) {u v : Fin n}
    (h : (aliceGraph G A).Adj u v) : ∃ j, G.Adj u v ∧ u ∈ (A j).val ∧ v ∈ (A j).val := by
  unfold aliceGraph at h
  rw [SimpleGraph.iSup_adj] at h
  exact h

theorem alice_bob_disjoint {n ℓ k : ℕ} {B : BlockSystem n ℓ k} (G : Graph n) (A : Tuple B)
    (U : Finset (Fin n)) : EdgeDisjoint (aliceGraph G A) (inducedEdges Gᶜ U) := by
  unfold EdgeDisjoint
  rw [Set.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.mem_edgeSet] at he he'
    obtain ⟨j, hj, -⟩ := alice_adj G A he
    have h2 : Gᶜ.Adj u v := he'.1
    rw [SimpleGraph.compl_adj] at h2
    exact h2.2 hj

end DetStreamClique.MaxClique.Aux_F3

open DetStreamClique.MaxClique in
theorem solution {n ℓ k : ℕ} (B : BlockSystem n ℓ k) {M : Type} [Fintype M]
    (π : OneWayProtocol (Graph n) (Graph n) M (Finset (Fin n)))
    (hvalid : ProtocolCliqueValid π) (G : Graph n) (r : ℝ)
    (hG : ∀ U : Finset (Fin n), G.IsClique (U : Set (Fin n)) → (U.card : ℝ) ≤ r)
    (hGc : ∀ U : Finset (Fin n), Gᶜ.IsClique (U : Set (Fin n)) → (U.card : ℝ) ≤ r)
    (A : Tuple B) (i : Fin ℓ) (a' : Finset (Fin n))
    (ha' : a' ∈ projectedFiber B π G (π.send (aliceGraph G A)) i) :
    ((π.receive (π.send (aliceGraph G A))
      (bobGraph B π G (π.send (aliceGraph G A)) i a')).card : ℝ) ≤ 2 * r := by
  set m := π.send (aliceGraph G A) with hm
  set C := commonCore B π G m i with hC
  set X := a' \ C with hX
  set OUT := π.receive m (bobGraph B π G m i a') with hOUT
  -- a' ⊆ block i
  have ha'sub : a' ⊆ B.block i := by
    simp only [projectedFiber, Finset.mem_image] at ha'
    obtain ⟨A'', -, rfl⟩ := ha'
    exact (A'' i).2.1
  -- clique property for every fiber element
  have hcl : ∀ A' ∈ fiber B π G m, (aliceGraph G A' ⊔ bobGraph B π G m i a').IsClique
      (OUT : Set (Fin n)) := by
    intro A' hA'
    have hs : π.send (aliceGraph G A') = m := by
      simpa [fiber] using hA'
    have := hvalid (aliceGraph G A') (bobGraph B π G m i a')
      (DetStreamClique.MaxClique.Aux_F3.alice_bob_disjoint G A' _)
    rw [hs] at this
    exact this
  have hAf : A ∈ fiber B π G m := by simp [fiber, hm]
  -- (a)
  have ha : Gᶜ.IsClique ((OUT ∩ X : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hu hv
    rw [SimpleGraph.compl_adj]
    refine ⟨huv, fun hGuv => ?_⟩
    have huX := hu.2
    rw [hX, Finset.mem_sdiff] at huX
    apply huX.2
    have hva : v ∈ a' := (Finset.mem_sdiff.1 hv.2).1
    rw [hC]
    simp only [commonCore, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    simp only [projectedFiber, Finset.mem_image] at ha
    obtain ⟨A', hA', rfl⟩ := ha
    have hadj := hcl A' hA' hu.1 hv.1 huv
    rcases hadj with hal | hbob
    · obtain ⟨j, -, huj, hvj⟩ := DetStreamClique.MaxClique.Aux_F3.alice_adj G A' hal
      by_cases hji : j = i
      · subst hji; exact huj
      · exfalso
        have hov := B.overlap i j (Ne.symm hji)
        have h2 : ({u, v} : Finset (Fin n)) ⊆ B.block i ∩ B.block j := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.2 ⟨ha'sub huX.1, (A' j).2.1 huj⟩
          · exact Finset.mem_inter.2 ⟨ha'sub hva, (A' j).2.1 hvj⟩
        have := Finset.card_le_card h2
        rw [Finset.card_pair huv] at this
        omega
    · exfalso
      have h2 : Gᶜ.Adj u v := hbob.1
      rw [SimpleGraph.compl_adj] at h2
      exact h2.2 hGuv
  -- (b)
  have hb : G.IsClique ((OUT \ X : Finset (Fin n)) : Set (Fin n)) := by
    intro u hu v hv huv
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hu hv
    rcases hcl A hAf hu.1 hv.1 huv with hal | hbob
    · obtain ⟨j, hj, -⟩ := DetStreamClique.MaxClique.Aux_F3.alice_adj G A hal
      exact hj
    · exact absurd hbob.2.1 hu.2
  have h1 := hGc _ ha
  have h2 := hG _ hb
  have hc : ((OUT ∩ X).card : ℝ) + ((OUT \ X).card : ℝ) = (OUT.card : ℝ) := by
    exact_mod_cast Finset.card_inter_add_card_sdiff OUT X
  linarith

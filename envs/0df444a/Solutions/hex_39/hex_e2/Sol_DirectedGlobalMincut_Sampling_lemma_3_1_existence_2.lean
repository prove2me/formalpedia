-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.lemma_3_1_existence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:16:31.258682+00:00
-- url     : https://prove2.me/submissions/49f52889-5fae-46d0-8342-5e7d4a970f72

import Mathlib
import Theorems.hex_9e.hex_ef.Thm_DirectedGlobalMincut_Sampling_assignment_flow
import Theorems.hex_5d.hex_e9.Thm_DirectedGlobalMincut_Sampling_claim_4_1
import Theorems.hex_e0.hex_a1.Thm_DirectedGlobalMincut_Sampling_claim_4_2
import Theorems.hex_27.hex_1d.Thm_DirectedGlobalMincut_Sampling_demand_flow_swap_mixture

open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (f : Fin k → Fin m → ℕ), (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      (∀ i, ∑ e, f i e = n - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + (f i e : ℝ)) S) ∧
      ∀ e, ∑ i, c i * (f i e : ℝ) ≤ q e := by
  classical
  obtain ⟨hq0, x, hx, hxq⟩ := hq
  obtain ⟨g, hg, hgx⟩ := claim_4_2 G r T hT q x hq0 hx hxq
  obtain ⟨ι, hι, w, R, σ, hw0, hw1, hval, hmarg⟩ :=
    demand_flow_swap_mixture G r T hT q g hg.1
  let s : Finset ι := Finset.univ.filter (fun i => 0 < w i)
  let eqv := s.equivFin
  let idx : Fin s.card → ι := fun j => (eqv.symm j).val
  have hidx : ∀ j, 0 < w (idx j) := fun j => (Finset.mem_filter.1 (eqv.symm j).2).2
  have hsum : ∀ F : ι → ℝ, (∀ i, w i = 0 → F i = 0) → ∑ j, F (idx j) = ∑ i, F i := by
    intro F hF
    rw [show (∑ j, F (idx j)) = ∑ i : s, F i.val from
      Equiv.sum_comp eqv.symm (fun i : s => F i.val)]
    rw [Finset.sum_coe_sort s F, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · exact (hF i (le_antisymm (not_lt.1 h) (hw0 i))).symm
  refine ⟨s.card, fun j => w (idx j), fun j e => if e ∈ R (idx j) then 1 else 0,
    fun j => hw0 _, ?_, fun j => ?_, fun e => ?_⟩
  · rw [hsum w (fun i h => h)]; exact hw1
  · obtain ⟨hsub, hroot, huniq, hinj, hsurj, hmem⟩ := hval _ (hidx j)
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      have : (R (idx j)).card = (Finset.univ.erase r).card := by
        apply Finset.card_bij (fun a _ => G.head a)
        · intro a ha; rw [Finset.mem_erase]; exact ⟨hroot a ha, Finset.mem_univ _⟩
        · intro a ha b hb hab
          obtain ⟨c, _, hcu⟩ := huniq (G.head a) (hroot a ha)
          exact (hcu a ⟨ha, rfl⟩).trans (hcu b ⟨hb, hab.symm⟩).symm
        · intro v hv
          obtain ⟨a, ⟨haR, hav⟩, _⟩ := huniq v (Finset.ne_of_mem_erase hv)
          exact ⟨a, haR, hav⟩
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    · obtain ⟨gi, hgi, hpi, -⟩ := assignment_flow G r T (R (idx j)) hsub hroot huniq (σ (idx j)) hinj
        hsurj hmem q
      have h := claim_4_1 G r T hT q gi hgi S hS
      rw [hpi] at h
      have hfun : (fun e => incidence T e + ((if e ∈ R (idx j) then 1 else 0 : ℕ) : ℝ)) =
          (fun e => incidence T e + incidence (R (idx j)) e) := by
        funext e; unfold incidence; split_ifs <;> simp_all
      rw [hfun]; exact h
  · have h1 : ∑ j, w (idx j) * ((if e ∈ R (idx j) then 1 else 0 : ℕ) : ℝ) =
        ∑ i, w i * incidence (R i) e := by
      rw [← hsum (fun i => w i * incidence (R i) e) (fun i h => by rw [h, zero_mul])]
      apply Finset.sum_congr rfl; intro j _
      unfold incidence; split_ifs <;> simp
    rw [h1, ← hmarg e, hgx]
    exact hxq e

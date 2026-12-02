-- Prove2me | solution 1 for SFLOracleLowerBound.Hardness.split_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:56.510623+00:00
-- url     : https://prove2.me/submissions/c9f0e389-03fb-4a34-a681-a8b5d39bf880

import Definitions.hex_c3.hex_69.Def_SFLOracleLowerBound_Hardness_Replication

set_option autoImplicit false

open SFLOracleLowerBound.Hardness

theorem solution {C : Type} [Fintype C] [DecidableEq C]
    (Γ : Finset (Equiv.Perm C)) (hΓ : PermutationGroup Γ) :
    Normalized (splitPenalty Γ) ∧ NonmonotoneSubmod.Shared.Submodular (splitPenalty Γ) := by
  classical
  have hcut (P A B : Finset C) :
      ((min ((A ∪ B) ∩ P).card (P \ (A ∪ B)).card : ℕ) : ℝ) +
        ((min ((A ∩ B) ∩ P).card (P \ (A ∩ B)).card : ℕ) : ℝ) ≤
      ((min (A ∩ P).card (P \ A).card : ℕ) : ℝ) +
        ((min (B ∩ P).card (P \ B).card : ℕ) : ℝ) := by
    have hmod := Finset.card_union_add_card_inter (A ∩ P) (B ∩ P)
    rw [← Finset.union_inter_distrib_right, ← Finset.inter_inter_distrib_right] at hmod
    have hPA : (P \ A).card + (A ∩ P).card = P.card := by
      simpa only [Finset.inter_comm] using Finset.card_sdiff_add_card_inter P A
    have hPB : (P \ B).card + (B ∩ P).card = P.card := by
      simpa only [Finset.inter_comm] using Finset.card_sdiff_add_card_inter P B
    have hPU : (P \ (A ∪ B)).card + ((A ∪ B) ∩ P).card = P.card := by
      simpa only [Finset.inter_comm] using Finset.card_sdiff_add_card_inter P (A ∪ B)
    have hPI : (P \ (A ∩ B)).card + ((A ∩ B) ∩ P).card = P.card := by
      simpa only [Finset.inter_comm] using Finset.card_sdiff_add_card_inter P (A ∩ B)
    have hiA : ((A ∩ B) ∩ P).card ≤ (A ∩ P).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨heAB, heP⟩ := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp heAB).1, heP⟩
    have hiB : ((A ∩ B) ∩ P).card ≤ (B ∩ P).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨heAB, heP⟩ := Finset.mem_inter.mp he
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp heAB).2, heP⟩
    have hnat :
        min ((A ∪ B) ∩ P).card (P \ (A ∪ B)).card +
          min ((A ∩ B) ∩ P).card (P \ (A ∩ B)).card ≤
        min (A ∩ P).card (P \ A).card + min (B ∩ P).card (P \ B).card := by
      omega
    exact_mod_cast hnat
  constructor
  · simp [Normalized, splitPenalty]
  · intro A B
    simp only [splitPenalty]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun P _ => hcut P A B)

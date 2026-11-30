-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:26:28.791418+00:00
-- url     : https://prove2.me/submissions/0bc5c2e3-5ba1-440e-8aba-26956fe137d6

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic

namespace SeymourMFMC.Binary

/-- Adding a member `A` with zero load to a packing with loads `≤ 1` and value `≥ τ - 1`
yields a packing of `L`. -/
private lemma c516_augment {α : Type*} [DecidableEq α] (L : Finset (Finset α))
    (hne : (blocker L).Nonempty) (q : Finset α → ℕ)
    (hq : ∀ y ∈ ground L, ∑ C ∈ L.filter (fun C => y ∈ C), q C ≤ 1)
    (A : Finset α) (hA : A ∈ L)
    (hA0 : ∀ y ∈ A, ∑ C ∈ L.filter (fun C => y ∈ C), q C = 0)
    (hv : tau L ≤ ∑ C ∈ L, q C + 1) : PacksW L (fun _ => 1) := by
  let q' : Finset α → ℕ := fun C => q C + if C = A then 1 else 0
  have hload : ∀ y, ∑ C ∈ L.filter (fun C => y ∈ C), q' C =
      ∑ C ∈ L.filter (fun C => y ∈ C), q C + if y ∈ A then 1 else 0 := by
    intro y
    simp only [q', Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_filter, hA]
  refine packsW_of_le hne q' (fun y hy => ?_) ?_
  · rw [hload y]
    by_cases hyA : y ∈ A
    · rw [hA0 y hyA, if_pos hyA]
    · rw [if_neg hyA]; simpa using hq y hy
  · rw [tauW_one]
    have : ∑ C ∈ L, q' C = ∑ C ∈ L, q C + 1 := by
      simp only [q', Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq']; simp [hA]
    omega

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (A : Finset α) (hA : A ∈ L) : 3 ≤ A.card := by
  have hc := hL.clutter
  have hb := hL.binary
  have hne : (blocker L).Nonempty := blocker_nonempty hc hL.ne_single
  obtain ⟨Bm, hBmmb, -⟩ := exists_mem_mb hne
  obtain ⟨hBm, hBmc⟩ := mem_mb.mp hBmmb
  let w : α → ℕ := fun a => if a ∈ A then 0 else 1
  have hwsum : ∀ B : Finset α, ∑ a ∈ B, w a + (A ∩ B).card = B.card := by
    intro B
    have h1 : ∑ a ∈ B, w a = (B.filter (fun a => a ∉ A)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w]; split_ifs <;> simp_all
    rw [h1, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
    rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
  have hmeet := blocker_meets hBm hA
  have hpos : 1 ≤ (A ∩ Bm).card := Finset.card_pos.mpr hmeet
  have hwBm := hwsum Bm
  have hlt : tauW L w < tau L := by
    have := tauW_le w hBm; omega
  obtain ⟨q, hq, hval⟩ := (packsW_iff hne).mp (hL.tau_min w hlt)
  obtain ⟨B0, hB0, hB0w⟩ := exists_tauW w hne
  have h3 := tauW_le w hBm
  have hq1 : ∀ y ∈ ground L, ∑ C ∈ L.filter (fun C => y ∈ C), q C ≤ 1 := by
    intro y hy; have := hq y hy; simp only [w] at this; split_ifs at this <;> omega
  have hA0 : ∀ y ∈ A, ∑ C ∈ L.filter (fun C => y ∈ C), q C = 0 := by
    intro y hy; have := hq y (subset_ground hA hy); simp only [w, if_pos hy] at this; omega
  have hnot : ¬ tau L ≤ ∑ C ∈ L, q C + 1 := fun h =>
    hL.not_packs (c516_augment L hne q hq1 A hA hA0 h)
  have h0 := hwsum B0
  have h2 := tau_le_card hB0
  have hodd := hb A hA B0 hB0
  have hge2 : 2 ≤ (A ∩ B0).card := by omega
  have hge3 : 3 ≤ (A ∩ B0).card := by
    rcases hodd with ⟨k, hk⟩; omega
  exact hge3.trans (Finset.card_le_card Finset.inter_subset_left)

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (A : Finset α) (hA : A ∈ L) : 3 ≤ A.card := by
  exact SeymourMFMC.Binary.solution_inner L hL A hA

-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:26:22.470687+00:00
-- url     : https://prove2.me/submissions/abc48ac5-a7ea-4e94-8b02-db7e907a48a0

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic

namespace SeymourMFMC.Binary

/-- Adding a member `A` with zero load to a packing with loads `≤ 1` and value `≥ τ - 1`
yields a packing of `L`. -/
private lemma c59_augment {α : Type*} [DecidableEq α] (L : Finset (Finset α))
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
    (x : α) (hx : x ∈ ground L) :
    ∃ B ∈ blocker L, x ∉ B ∧ B.card % 2 ≠ tau L % 2 := by
  have hc := hL.clutter
  have hb := hL.binary
  have hne : (blocker L).Nonempty := blocker_nonempty hc hL.ne_single
  obtain ⟨Bx, hBxmb, hxBx⟩ := exists_mb_of_critical hL.critical hx
  obtain ⟨hBx, hBxc⟩ := mem_mb.mp hBxmb
  let w : α → ℕ := fun a => if a = x then 0 else 1
  have hwsum : ∀ B : Finset α, ∑ a ∈ B, w a + (if x ∈ B then 1 else 0) = B.card := by
    intro B
    have : ∑ a ∈ B, w a = ∑ a ∈ B, (1 - if a = x then 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w]; split_ifs <;> rfl
    have h2 : ∑ a ∈ B, w a + ∑ a ∈ B, (if a = x then 1 else 0) = B.card := by
      rw [← Finset.sum_add_distrib]
      simp only [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [w]; split_ifs <;> rfl
    rw [Finset.sum_ite_eq'] at h2
    exact h2
  have htau1 : 1 ≤ tau L := by
    rw [← hBxc]; exact Finset.card_pos.mpr ⟨x, hxBx⟩
  have hwBx : ∑ a ∈ Bx, w a = tau L - 1 := by
    have := hwsum Bx; rw [if_pos hxBx] at this; omega
  have hlt : tauW L w < tau L := by
    have := tauW_le w hBx; omega
  obtain ⟨q, hq, hval⟩ := (packsW_iff hne).mp (hL.tau_min w hlt)
  -- the value is τ - 1
  have hval' : ∑ C ∈ L, q C = tau L - 1 := by
    obtain ⟨B0, hB0, hB0w⟩ := exists_tauW w hne
    have h1 := hwsum B0
    have h2 := tau_le_card hB0
    have h3 := tauW_le w hBx
    split_ifs at h1 <;> omega
  -- loads ≤ 1
  have hq1 : ∀ y ∈ ground L, ∑ C ∈ L.filter (fun C => y ∈ C), q C ≤ 1 := by
    intro y hy; have := hq y hy; simp only [w] at this; split_ifs at this <;> omega
  let U := (ground L).filter (fun y => 0 < ∑ C ∈ L.filter (fun C => y ∈ C), q C)
  have hU : Meets L U := by
    intro A hA
    by_contra hAU
    rw [Finset.not_nonempty_iff_eq_empty] at hAU
    apply hL.not_packs
    refine c59_augment L hne q hq1 A hA (fun y hyA => ?_) (by omega)
    by_contra hpos
    have hyU : y ∈ U := Finset.mem_filter.mpr ⟨subset_ground hA hyA, Nat.pos_of_ne_zero hpos⟩
    have : y ∈ A ∩ U := Finset.mem_inter.mpr ⟨hyA, hyU⟩
    rw [hAU] at this; simp at this
  obtain ⟨B, hB, hBU⟩ := exists_blocker_subset L U hU
  refine ⟨B, hB, fun hxB => ?_, ?_⟩
  · have hxU := hBU hxB
    rw [Finset.mem_filter] at hxU
    have := hq x hx
    simp only [w, if_pos rfl] at this
    omega
  · have hload1 : ∀ y ∈ B, ∑ C ∈ L.filter (fun C => y ∈ C), q C = 1 := by
      intro y hy
      have hyU := hBU hy
      rw [Finset.mem_filter] at hyU
      have := hq1 y hyU.1
      omega
    have hmod := sum_load_mod_two hb q hB
    rw [Finset.sum_congr rfl hload1, hval'] at hmod
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hmod
    rw [hmod]
    omega

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) :
    ∃ B ∈ blocker L, x ∉ B ∧ B.card % 2 ≠ tau L % 2 := by
  exact SeymourMFMC.Binary.solution_inner L hL x hx

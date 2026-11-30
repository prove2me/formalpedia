-- Prove2me | solution 1 for SeymourMFMC.Binary.claim_5_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:23:15.738707+00:00
-- url     : https://prove2.me/submissions/a5af005d-007b-43f6-b69e-24b3e532f487

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_ca.hex_63.Def_SMFC_Basic
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit
import Theorems.hex_b3.hex_d4.Thm_SeymourMFMC_Binary_claim_5_13
import Theorems.hex_f8.hex_94.Thm_SeymourMFMC_Binary_zblock_spec

namespace SeymourMFMC.Binary

private lemma c515_pair {α : Type*} [DecidableEq α] {y z : α} (hyz : y ≠ z) (B : Finset α) :
    (B \ {y, z}).card + (if y ∈ B then 1 else 0) + (if z ∈ B then 1 else 0) = B.card := by
  have h := Finset.card_sdiff_add_card_inter B {y, z}
  have hi : (B ∩ {y, z}).card = (if y ∈ B then 1 else 0) + (if z ∈ B then 1 else 0) := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
      Finset.sum_pair hyz]
  omega

private lemma c515_card4 {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (B : Finset α) :
    ({a, b, c, d} ∩ B).card = (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) +
      (if c ∈ B then 1 else 0) + (if d ∈ B then 1 else 0) := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
  rw [Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_pair hcd]
  ring

private lemma c515_block {α : Type*} [DecidableEq α] {L : Finset (Finset α)} (hL : MinCE L)
    {Zi : Finset α} (hZi : Zi ∈ Zblocks L) {u : α} (hu : u ∈ Zi) :
    u ∈ Zset L ∧ Zblock L u = Zi := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZi
  have hs := zblock_spec L hL z hz
  exact ⟨hs.2.1 hu, hs.2.2.1 u hu⟩

theorem solution_inner {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (xi yi xj yj : α) (hxi : xi ∈ Zi) (hyi : yi ∈ Zi) (hxyi : yi ∉ point L xi)
    (hxj : xj ∈ Zj) (hyj : yj ∈ Zj) (hxyj : yj ∉ point L xj) :
    IsCircuit L {xi, yi, xj, yj} := by
  have hcl := hL.clutter
  have hbin := hL.binary
  have hZG : ∀ u ∈ Zset L, u ∈ ground L := fun u hu => (Finset.mem_filter.mp hu).1
  -- cross non-parallelism
  have cr : ∀ u ∈ Zi, ∀ v ∈ Zj, v ∉ point L u ∧ u ∉ point L v := by
    intro u hu v hv
    obtain ⟨huZ, hbu⟩ := c515_block hL hZi hu
    obtain ⟨hvZ, hbv⟩ := c515_block hL hZj hv
    have key : ∀ a b : α, a ∈ Zset L → b ∈ point L a → Zblock L b = Zblock L a := by
      intro a b ha hb
      exact (zblock_spec L hL a ha).2.2.1 b (Finset.mem_union_left _ hb)
    refine ⟨fun h => hij ?_, fun h => hij ?_⟩
    · rw [← hbu, ← hbv, key u v huZ h]
    · rw [← hbu, ← hbv, key v u hvZ h]
  have ne_of : ∀ u v : α, v ∉ point L u → u ≠ v := by
    intro u v h huv; subst huv; exact h (mem_point_self L u)
  obtain ⟨hxiZ, hbxi⟩ := c515_block hL hZi hxi
  obtain ⟨hyiZ, -⟩ := c515_block hL hZi hyi
  obtain ⟨hxjZ, hbxj⟩ := c515_block hL hZj hxj
  obtain ⟨hyjZ, -⟩ := c515_block hL hZj hyj
  have n2 : xi ∉ point L yi := fun h => hxyi (mem_point_comm hcl hbin (hZG _ hyiZ) h)
  have n4 : xj ∉ point L yj := fun h => hxyj (mem_point_comm hcl hbin (hZG _ hyjZ) h)
  -- arrows yi → xi, yj → xj
  have ai : Arrow L yi xi :=
    ((zblock_spec L hL xi hxiZ).2.2.2.1 yi hyiZ).mpr ⟨hbxi ▸ hyi, hxyi⟩
  have aj : Arrow L yj xj :=
    ((zblock_spec L hL xj hxjZ).2.2.2.1 yj hyjZ).mpr ⟨hbxj ▸ hyj, hxyj⟩
  have p1 := claim_5_13 L hL yi xi hyiZ hxiZ ai
  have p2 := claim_5_13 L hL yj xj hyjZ hxjZ aj
  have e1 := ne_of _ _ hxyi
  have e2 := ne_of _ _ (cr xi hxi xj hxj).1
  have e3 := ne_of _ _ (cr xi hxi yj hyj).1
  have e4 := ne_of _ _ (cr yi hyi xj hxj).1
  have e5 := ne_of _ _ (cr yi hyi yj hyj).1
  have e6 := ne_of _ _ hxyj
  have hcyc : IsCycle L {xi, yi, xj, yj} := by
    refine ⟨?_, fun B hB => ?_⟩
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> exact hZG _ (by assumption)
    · rw [c515_card4 e1 e2 e3 e4 e5 e6 B, Nat.even_iff]
      have a1 := p1 B hB
      have a2 := p2 B hB
      have c1 := c515_pair (Ne.symm e1) B
      have c2 := c515_pair (Ne.symm e6) B
      by_cases h1 : xi ∈ B <;> by_cases h2 : yi ∈ B <;> by_cases h3 : xj ∈ B <;>
        by_cases h4 : yj ∈ B <;> simp only [h1, h2, h3, h4, if_true, if_false] at c1 c2 ⊢ <;>
        omega
  have hcard : ({xi, yi, xj, yj} : Finset α).card ≤ 5 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.succ_le_succ (Finset.card_insert_le _ _)) ?_
    have := Finset.card_le_two (a := xj) (b := yj)
    omega
  refine isCircuit_of_isCycle_small hcl hbin hcyc ⟨xi, by simp⟩ hcard ?_
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact (hxy rfl).elim
    | exact hxyi
    | exact n2
    | exact hxyj
    | exact n4
    | exact (cr _ hxi _ hxj).1
    | exact (cr _ hxi _ hyj).1
    | exact (cr _ hyi _ hxj).1
    | exact (cr _ hyi _ hyj).1
    | exact (cr _ hxi _ hxj).2
    | exact (cr _ hxi _ hyj).2
    | exact (cr _ hyi _ hxj).2
    | exact (cr _ hyi _ hyj).2

end SeymourMFMC.Binary

open SeymourMFMC.Binary in
theorem solution {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (xi yi xj yj : α) (hxi : xi ∈ Zi) (hyi : yi ∈ Zi) (hxyi : yi ∉ point L xi)
    (hxj : xj ∈ Zj) (hyj : yj ∈ Zj) (hxyj : yj ∉ point L xj) :
    IsCircuit L {xi, yi, xj, yj} := by
  exact SeymourMFMC.Binary.solution_inner L hL Zi Zj hZi hZj hij xi yi xj yj hxi hyi hxyi hxj hyj hxyj

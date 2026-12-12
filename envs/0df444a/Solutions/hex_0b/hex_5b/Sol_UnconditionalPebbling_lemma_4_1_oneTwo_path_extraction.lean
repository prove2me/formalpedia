-- Prove2me | solution 1 for UnconditionalPebbling.lemma_4_1_oneTwo_path_extraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:02:07.716231+00:00
-- url     : https://prove2.me/submissions/b35132df-cc96-4a55-8f3d-4139e3ebf6b5

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_79.hex_8e.Thm_UnconditionalPebbling_natSum_le_of_le
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single
import Theorems.hex_51.hex_39.Thm_UnconditionalPebbling_pebStep_from_oneTwo
import Theorems.hex_ca.hex_d2.Thm_UnconditionalPebbling_pebStep_total_dec
import Theorems.hex_b7.hex_83.Thm_UnconditionalPebbling_total_of_stackedAt

open UnconditionalPebbling

theorem solution {n : Nat} {G : SimpleGraph n} :
    ∀ {c cf : Config} {cur : Nat},
      PebReach G c cf → IsOneTwoState n c cur → IsStacked n cf →
      ∃ p : List Nat,
        p.length = total n c - 2 ∧
        cur ∉ p ∧ AllDistinct p ∧ IsValidPath G cur p ∧
        (∀ x, x ∈ p → x < n ∧ c x = 1) ∧
        (∀ x, x < n → x ≠ cur → c x = 1 → x ∈ p) := by
  intro c cf cur hr
  induction hr generalizing cur with
  | refl c =>
    intro h12 ⟨z, hzlt, hcz1, hz0⟩
    have hcurz : cur = z := by
      by_cases hcz : cur = z
      · exact hcz
      · have := hz0 cur h12.1 hcz; have := h12.2.1; omega
    subst hcurz
    have htot : total n c = 2 := by rw [total_of_stackedAt ⟨hzlt, hcz1, hz0⟩, h12.2.1]
    refine ⟨[], by rw [htot]; rfl, by simp, trivial, trivial, (fun _ h => nomatch h), ?_⟩
    intro x hx hxz hcx
    exact False.elim (by have := hz0 x hx hxz; omega)
  | step hs hrest ih =>
    rename_i c1 c2 c3
    intro h12 hst3
    obtain ⟨hu_eq, hcases⟩ := pebStep_from_oneTwo h12 hs
    have hne : hs.v ≠ cur := fun e => by
      have h1 : hs.v = hs.u := by omega
      have ha := hs.hadj; rw [h1] at ha
      exact G.loopless hs.u ha
    rcases hcases with ⟨hcv1, h12_2, hc2cur0⟩ | ⟨hcv0, hdead⟩
    · obtain ⟨p2, hlen2, hvnot, hdist2, hpath2, hmem2, hcov2⟩ := ih h12_2 hst3
      have htot_dec := pebStep_total_dec hs
      have htot2_ge2 : 2 ≤ total n c2 := by
        have hle : natSum n (fun i => if i = hs.v then 2 else 0) ≤ total n c2 := by
          unfold total
          apply natSum_le_of_le; intro i _
          by_cases hiv : i = hs.v
          · subst hiv; simp [h12_2.2.1]
          · simp [hiv]
        rw [natSum_single n hs.v 2 hs.hv] at hle; exact hle
      have hcurnot2 : cur ∉ p2 := by
        intro hmem
        have := (hmem2 cur hmem).2
        omega
      refine ⟨hs.v :: p2, by simp [hlen2]; omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro hm
        cases hm with
        | head => exact hne rfl
        | tail _ h => exact hcurnot2 h
      · exact ⟨fun y hy heq => hvnot (heq ▸ hy), hdist2⟩
      · exact ⟨hs.hv, hu_eq ▸ hs.hadj, hpath2⟩
      · intro x hx
        cases hx with
        | head => exact ⟨hs.hv, hcv1⟩
        | tail _ hm =>
          obtain ⟨hxlt, hc2x⟩ := hmem2 x hm
          have hxv : x ≠ hs.v := fun e => hvnot (e ▸ hm)
          have hxc : x ≠ cur := fun e => hcurnot2 (e ▸ hm)
          have hstep_x := hs.heq x hxlt
          simp [moveCfg, hu_eq, hxc, hxv] at hstep_x
          exact ⟨hxlt, by omega⟩
      · intro x hx hxc hc1x
        by_cases hxv : x = hs.v
        · subst hxv; exact List.Mem.head p2
        · apply List.Mem.tail hs.v
          apply hcov2 x hx hxv
          have hstep_x := hs.heq x hx
          simp [moveCfg, hu_eq, hxc, hxv] at hstep_x
          omega
    · -- Deadlocked (`∀ i < n, c2 i ≤ 1`): no further moves possible, so `c2 = c3` is stacked!
      have hc2eq3 : ∀ i, i < n → c2 i = c3 i := by
        cases hrest with
        | refl _ => intro _ _; rfl
        | step hs2 _ =>
          exact False.elim (by have := hdead hs2.u hs2.hu; have := hs2.hge; omega)
      have hc2v1 : c2 hs.v = 1 := by
        rw [hs.heq hs.v hs.hv]; unfold moveCfg; rw [hu_eq]; simp [hne, hcv0]
      obtain ⟨z, hzlt, hcz1, hz0⟩ := hst3
      have hvz : hs.v = z := by
        by_cases hv : hs.v = z
        · exact hv
        · have := hz0 hs.v hs.hv hv
          have := hc2eq3 hs.v hs.hv
          omega
      have hc1_all0 : ∀ x, x < n → x ≠ cur → c1 x = 0 := by
        intro x hx hxc
        by_cases hxv : x = hs.v
        · subst hxv; exact hcv0
        · have hstep_x := hs.heq x hx
          simp [moveCfg, hu_eq, hxc, hxv] at hstep_x
          have := hc2eq3 x hx
          have hxz : x ≠ z := hvz ▸ hxv
          have := hz0 x hx hxz
          omega
      have htot1 : total n c1 = 2 := by
        unfold total
        rw [natSum_congr (g := fun i => if i = cur then 2 else 0) (fun i hi => by
          by_cases hic : i = cur
          · subst hic; simp [h12.2.1]
          · simp [hic, hc1_all0 i hi hic])]
        exact natSum_single n cur 2 h12.1
      refine ⟨[], by rw [htot1]; rfl, by simp, trivial, trivial, (fun _ h => nomatch h), ?_⟩
      intro x hx hxc hc1x
      exact False.elim (by have := hc1_all0 x hx hxc; omega)

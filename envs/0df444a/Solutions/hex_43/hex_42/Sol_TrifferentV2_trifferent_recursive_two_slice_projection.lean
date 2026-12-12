-- Prove2me | solution 1 for TrifferentV2.trifferent_recursive_two_slice_projection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:32:54.645305+00:00
-- url     : https://prove2.me/submissions/20db52eb-8da3-4894-9d9b-cafe85cd30d9

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_46.hex_fd.Thm_TrifferentV2_mem_sliceTails_iff
import Theorems.hex_69.hex_f7.Thm_TrifferentV2_sliceTails_nodup
import Theorems.hex_11.hex_f5.Thm_TrifferentV2_trifferentAt_eq_two_false
import Theorems.hex_69.hex_c5.Thm_TrifferentV2_trifferentAt_same_or_two_heads

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) (C : List Word)
    (hC : IsTrifferentCode (n + 1) C) (a b : Sym) (hab : a ≠ b)
    (hge3 : (sliceTails a C).length + (sliceTails b C).length ≥ 3) :
    (∀ w, w ∈ sliceTails a C → w ∉ sliceTails b C) ∧
    IsTrifferentCode n (sliceTails a C ++ sliceTails b C) ∧
    (sliceTails a C ++ sliceTails b C).length = (sliceTails a C).length + (sliceTails b C).length := by
  have hdisj : ∀ w, w ∈ sliceTails a C → w ∉ sliceTails b C := by
    intro w hwa hwb
    have hlen_ab : (sliceTails a C).length + (sliceTails b C).length ≥ 3 := hge3
    have haw : a :: w ∈ C := (mem_sliceTails_iff a C w).mp hwa
    have hbw : b :: w ∈ C := (mem_sliceTails_iff b C w).mp hwb
    have hne_ab : a :: w ≠ b :: w := fun h => hab (List.cons.inj h).1
    -- Since |sliceTails a C| + |sliceTails b C| >= 3, at least one of them has a word != w
    have hex : ∃ (c : Sym) (w' : Word), (c = a ∨ c = b) ∧ w' ∈ sliceTails c C ∧ w' ≠ w := by
      have hcases : (sliceTails a C).length ≥ 2 ∨ (sliceTails b C).length ≥ 2 := by omega
      rcases hcases with ha2 | hb2
      · have hnd_a := sliceTails_nodup a C hC.1
        have hlt : ((sliceTails a C).erase w).length ≥ 1 := by
          rw [List.length_erase_of_mem hwa]; omega
        match hlist : (sliceTails a C).erase w with
        | [] => simp [hlist] at hlt
        | u :: _ =>
          have hu_er : u ∈ (sliceTails a C).erase w := by rw [hlist]; simp
          have hu_in : u ∈ sliceTails a C := List.mem_of_mem_erase hu_er
          have hu_ne : u ≠ w := by
            intro heq; subst heq
            exact (List.Nodup.not_mem_erase hnd_a) hu_er
          exact ⟨a, u, Or.inl rfl, hu_in, hu_ne⟩
      · have hnd_b := sliceTails_nodup b C hC.1
        have hlt : ((sliceTails b C).erase w).length ≥ 1 := by
          rw [List.length_erase_of_mem hwb]; omega
        match hlist : (sliceTails b C).erase w with
        | [] => simp [hlist] at hlt
        | u :: _ =>
          have hu_er : u ∈ (sliceTails b C).erase w := by rw [hlist]; simp
          have hu_in : u ∈ sliceTails b C := List.mem_of_mem_erase hu_er
          have hu_ne : u ≠ w := by
            intro heq; subst heq
            exact (List.Nodup.not_mem_erase hnd_b) hu_er
          exact ⟨b, u, Or.inr rfl, hu_in, hu_ne⟩
    rcases hex with ⟨c, w', hc, hcw', hne_w⟩
    have hcw_in : c :: w' ∈ C := (mem_sliceTails_iff c C w').mp hcw'
    have hne1 : a :: w ≠ c :: w' := fun h => hne_w (List.cons.inj h).2.symm
    have hne2 : b :: w ≠ c :: w' := fun h => hne_w (List.cons.inj h).2.symm
    have htr := hC.2.2 (a :: w) haw (b :: w) hbw (c :: w') hcw_in hne_ab hne2 hne1
    have htr_tail := trifferentAt_same_or_two_heads a b a b c w w w'
      (Or.inl rfl) (Or.inr rfl) hc htr
    rw [trifferentAt_eq_two_false w w'] at htr_tail
    contradiction
  refine ⟨hdisj, ?_, List.length_append⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨sliceTails_nodup a C hC.1, sliceTails_nodup b C hC.1, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact hdisj x hx hy
  · intro w hw
    rw [List.mem_append] at hw
    rcases hw with hwa | hwb
    · have := hC.2.1 (a :: w) ((mem_sliceTails_iff a C w).mp hwa)
      simp at this; exact this
    · have := hC.2.1 (b :: w) ((mem_sliceTails_iff b C w).mp hwb)
      simp at this; exact this
  · intro x hx y hy z hz hxy hyz hxz
    have lift : ∀ u ∈ sliceTails a C ++ sliceTails b C,
        ∃ c : Sym, (c = a ∨ c = b) ∧ (c :: u) ∈ C := by
      intro u hu
      rw [List.mem_append] at hu
      rcases hu with hua | hub
      · exact ⟨a, Or.inl rfl, (mem_sliceTails_iff a C u).mp hua⟩
      · exact ⟨b, Or.inr rfl, (mem_sliceTails_iff b C u).mp hub⟩
    rcases lift x hx with ⟨cx, hcx, hcx_in⟩
    rcases lift y hy with ⟨cy, hcy, hcy_in⟩
    rcases lift z hz with ⟨cz, hcz, hcz_in⟩
    have hne1 : cx :: x ≠ cy :: y := fun h => hxy (List.cons.inj h).2
    have hne2 : cy :: y ≠ cz :: z := fun h => hyz (List.cons.inj h).2
    have hne3 : cx :: x ≠ cz :: z := fun h => hxz (List.cons.inj h).2
    have htr := hC.2.2 (cx :: x) hcx_in (cy :: y) hcy_in (cz :: z) hcz_in hne1 hne2 hne3
    exact trifferentAt_same_or_two_heads a b cx cy cz x y z hcx hcy hcz htr

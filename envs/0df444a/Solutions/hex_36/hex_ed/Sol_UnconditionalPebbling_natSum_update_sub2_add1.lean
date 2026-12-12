-- Prove2me | solution 1 for UnconditionalPebbling.natSum_update_sub2_add1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:58:35.603766+00:00
-- url     : https://prove2.me/submissions/82d2de5b-04f2-4c05-a24a-5ec0f27c51b4

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV
import Theorems.hex_16.hex_2c.Thm_UnconditionalPebbling_natSum_add
import Theorems.hex_f3.hex_48.Thm_UnconditionalPebbling_natSum_congr
import Theorems.hex_80.hex_85.Thm_UnconditionalPebbling_natSum_single

open UnconditionalPebbling

theorem solution {n u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (c : Nat → Nat) (hcu : 2 ≤ c u) :
    natSum n (fun i => if i = u then c u - 2 else if i = v then c v + 1 else c i) + 1 =
    natSum n c := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero u hu)
  | succ k ih =>
    simp only [natSum]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hult | rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
      · have hku : k ≠ u := Nat.ne_of_gt hult
        have hkv : k ≠ v := Nat.ne_of_gt hvlt
        simp only [hku, hkv, ↓reduceIte]
        have := ih hult hvlt
        omega
      · have hku : k ≠ u := Nat.ne_of_gt hult
        rw [hveq]
        simp only [hku, ↓reduceIte]
        have hsub : natSum k (fun i => if i = u then c u - 2 else if i = k then c k + 1 else c i) + 2 =
            natSum k c := by
          have hcongr :
              natSum k (fun i => if i = u then c u - 2 else if i = k then c k + 1 else c i) =
              natSum k (fun i => if i = u then c u - 2 else c i) := by
            apply natSum_congr; intro i hi
            have hik : i ≠ k := Nat.ne_of_lt hi
            by_cases hiu : i = u <;> simp [hiu, hik]
          rw [hcongr]
          have hsplit : natSum k (fun i => if i = u then c u - 2 else c i) +
              natSum k (fun i => if i = u then 2 else 0) = natSum k c := by
            rw [← natSum_add]
            apply natSum_congr; intro i _
            by_cases hiu : i = u
            · rw [hiu]; simp; omega
            · simp [hiu]
          rw [natSum_single k u 2 hult] at hsplit
          exact hsplit
        omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hvlt | hveq
      · simp only [↓reduceIte]
        have hadd : natSum u (fun i => if i = u then c u - 2 else if i = v then c v + 1 else c i) =
            natSum u c + 1 := by
          have hcongr :
              natSum u (fun i => if i = u then c u - 2 else if i = v then c v + 1 else c i) =
              natSum u (fun i => c i + if i = v then 1 else 0) := by
            apply natSum_congr; intro i hi
            have hiu : i ≠ u := Nat.ne_of_lt hi
            by_cases hiv : i = v
            · rw [hiv]; simp [huv.symm]
            · simp [hiu, hiv]
          rw [hcongr, natSum_add, natSum_single u v 1 hvlt]
        rw [hadd]; omega
      · exact False.elim (huv hveq.symm)

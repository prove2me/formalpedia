-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_m4_cross_channel_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:24:41.129502+00:00
-- url     : https://prove2.me/submissions/f5f03479-d4a3-41bd-9c59-bea85289c846

import Theorems.hex_ae.hex_31.Thm_HypercubeStarConesSNF_mul_le_mul_both

open HypercubeStarConesSNF

theorem solution (s m : Nat) (hm : 2 ≤ m) :
    (s * s * m = 4 ↔ m = 4 ∧ s = 1) ∧
    ((s + 1) * (s + 1) * m = (s + 2) * (s + 2) ↔ m = 4 ∧ s = 0) := by
  constructor
  · constructor
    · intro h
      have hs0 : s ≠ 0 := by intro hz; subst hz; omega
      if hs1 : s = 1 then
        subst hs1; exact ⟨by omega, rfl⟩
      else
        have hs2 : 2 ≤ s := by omega
        have hss : 4 ≤ s * s := mul_le_mul_both hs2 hs2
        have hssm : 4 * 2 ≤ s * s * m := mul_le_mul_both hss hm
        omega
    · rintro ⟨rfl, rfl⟩; decide
  · constructor
    · intro h
      if hs0 : s = 0 then
        subst hs0; exact ⟨by omega, rfl⟩
      else
        if hs1 : s = 1 then
          subst hs1; omega
        else
          have hs2 : 2 ≤ s := by omega
          have hL : (s + 2) * (s + 2) = s * s + 4 * s + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have hR : 2 * ((s + 1) * (s + 1)) = 2 * (s * s) + 4 * s + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have hsq : 4 ≤ s * s := mul_le_mul_both hs2 hs2
          have h2le : 2 * ((s + 1) * (s + 1)) ≤ (s + 1) * (s + 1) * m := by
            rw [Nat.mul_comm 2 ((s + 1) * (s + 1))]
            exact Nat.mul_le_mul_left ((s + 1) * (s + 1)) hm
          omega
    · rintro ⟨rfl, rfl⟩; decide

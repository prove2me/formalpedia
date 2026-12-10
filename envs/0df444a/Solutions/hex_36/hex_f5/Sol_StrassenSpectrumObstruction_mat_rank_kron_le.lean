-- Prove2me | solution 1 for StrassenSpectrumObstruction.mat_rank_kron_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:45:16.312777+00:00
-- url     : https://prove2.me/submissions/6cedb46f-45d5-45c8-9c51-70bf126ee564

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
import Theorems.hex_c4.hex_28.Thm_StrassenSpectrumObstruction_ringSum_ext
import Theorems.hex_7b.hex_8b.Thm_StrassenSpectrumObstruction_ringSum_mul_split

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) {m1 n1 m2 n2 r1 r2 : Nat}
    (A : Mat K m1 n1) (B : Mat K m2 n2)
    (hA : HasRankLe R A r1) (hB : HasRankLe R B r2) :
    HasRankLe R (matKron R A B) (r1 * r2) := by
  obtain ⟨UA, VA, hUV_A⟩ := hA
  obtain ⟨UB, VB, hUV_B⟩ := hB
  refine ⟨matKron R UA UB, matKron R VA VB, fun i j => ?_⟩
  unfold matMul matKron
  if hm2 : m2 = 0 then
    subst hm2
    have hi0 : i.val < 0 := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq (Nat.mul_zero m1))
    exact absurd hi0 (Nat.not_lt_zero _)
  else if hn2 : n2 = 0 then
    subst hn2
    have hj0 : j.val < 0 := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_eq (Nat.mul_zero n1))
    exact absurd hj0 (Nat.not_lt_zero _)
  else
    simp only [hm2, hn2, dite_false]
    if hr2 : r2 = 0 then
      subst hr2
      simp only [Nat.mul_zero, ringSum]
      rw [hUV_B ⟨i.val % m2, _⟩ ⟨j.val % n2, _⟩]
      simp only [matMul, ringSum]
      rw [R.mul_comm, R.zero_mul]
    else
      simp only [hr2, dite_false]
      rw [hUV_A, hUV_B]
      unfold matMul
      rw [ringSum_mul_split R r2 (Nat.pos_of_ne_zero hr2) r1]
      apply ringSum_ext R (r1 * r2)
      intro idx
      rw [R.mul_assoc, ← R.mul_assoc (VA _ _), R.mul_comm (VA _ _) (UB _ _),
          R.mul_assoc (UB _ _), ← R.mul_assoc]

-- Prove2me | solution 1 for QuditBH.symplectic_subgroup_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:04:21.230809+00:00
-- url     : https://prove2.me/submissions/bce737ff-c477-4323-be8b-5f089a93e6dc

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem solution (K : Int) (l m a b l' m' : Int)
    (hbez : (a * l + b * m) % K = 1 % K) :
    (∃ k : Int, l' % K = (k * l) % K ∧ m' % K = (k * m) % K) ↔
      (l * m' - l' * m) % K = 0 := by
  constructor
  · rintro ⟨k, hl', hm'⟩
    have h1 : (l * m') % K = (l * (k * m)) % K := by
      rw [Int.mul_emod, hm', ← Int.mul_emod]
    have h2 : (l' * m) % K = ((k * l) * m) % K := by
      rw [Int.mul_emod, hl', ← Int.mul_emod]
    have heq : l * (k * m) = (k * l) * m := by
      rw [← Int.mul_assoc, Int.mul_comm l k]
    rw [Int.sub_emod, h1, h2, heq]
    simp
  · intro hsymp
    refine ⟨a * l' + b * m', ?_, ?_⟩
    · have hid : (a * l' + b * m') * l - l' =
          (a * l + b * m - 1) * l' + b * (l * m' - l' * m) := by
        rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_sub]
        have t1 : a * l' * l = a * l * l' := by
          rw [Int.mul_assoc, Int.mul_comm l' l, ← Int.mul_assoc]
        have t2 : b * m' * l = b * (l * m') := by
          rw [Int.mul_assoc, Int.mul_comm m' l]
        have t3 : b * m * l' = b * (l' * m) := by
          rw [Int.mul_assoc, Int.mul_comm m l']
        rw [t1, t2, t3]
        omega
      have hbez0 : (a * l + b * m - 1) % K = 0 := by
        rw [Int.sub_emod, hbez]
        simp
      have hmod0 : ((a * l' + b * m') * l - l') % K = 0 := by
        rw [hid, Int.add_emod, Int.mul_emod, hbez0, Int.zero_mul, Int.zero_emod,
            Int.mul_emod b, hsymp, Int.mul_zero, Int.zero_emod]
        simp
      have hlt : ∀ u v : Int, (u - v) % K = 0 -> u % K = v % K := by
        intro u v huv
        have hdiv : K ∣ (u - v) := Int.dvd_of_emod_eq_zero huv
        rcases hdiv with ⟨q, hq⟩
        have hu : u = v + K * q := by omega
        rw [hu, Int.add_mul_emod_self_left]
      exact (hlt ((a * l' + b * m') * l) l' hmod0).symm
    · have hid : (a * l' + b * m') * m - m' =
          (a * l + b * m - 1) * m' - a * (l * m' - l' * m) := by
        rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.one_mul, Int.mul_sub]
        have t1 : a * l' * m = a * (l' * m) := by rw [Int.mul_assoc]
        have t2 : b * m' * m = b * m * m' := by
          rw [Int.mul_assoc, Int.mul_comm m' m, ← Int.mul_assoc]
        have t3 : a * l * m' = a * (l * m') := by rw [Int.mul_assoc]
        rw [t1, t2, t3]
        omega
      have hbez0 : (a * l + b * m - 1) % K = 0 := by
        rw [Int.sub_emod, hbez]
        simp
      have hmod0 : ((a * l' + b * m') * m - m') % K = 0 := by
        rw [hid, Int.sub_emod, Int.mul_emod, hbez0, Int.zero_mul, Int.zero_emod,
            Int.mul_emod a, hsymp, Int.mul_zero, Int.zero_emod]
        simp
      have hlt : ∀ u v : Int, (u - v) % K = 0 -> u % K = v % K := by
        intro u v huv
        have hdiv : K ∣ (u - v) := Int.dvd_of_emod_eq_zero huv
        rcases hdiv with ⟨q, hq⟩
        have hu : u = v + K * q := by omega
        rw [hu, Int.add_mul_emod_self_left]
      exact (hlt ((a * l' + b * m') * m) m' hmod0).symm

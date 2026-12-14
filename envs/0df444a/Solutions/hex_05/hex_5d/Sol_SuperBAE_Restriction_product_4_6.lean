-- Prove2me | solution 1 for SuperBAE.Restriction.product_4_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:09:32.803244+00:00
-- url     : https://prove2.me/submissions/a85626bb-f4b6-4247-b7f6-bc610b308624

import Mathlib
import Definitions.hex_f7.hex_e2.Def_SuperBAE_Restriction_Model

open SuperBAE.Restriction

theorem solution (L : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ)
    (hA1 : odd k ≠ odd (k + 1)) (hA2k : 2 ≤ k) (hA2d : k + 2 ≤ d)
    (hn : numOdd odd d < numEven odd d)
    (hR1 : roots (k - 1) = roots (k + 1)) (hreg : Regular L odd d roots) :
    ∀ u ∈ roots (k - 1), eq4_2 L odd d roots k u → eq4_4 L odd d roots k u →
      eq4_6 L odd d roots k u := by
  intro u hu h2 h4
  have hk1 : k - 1 ∈ Finset.Icc 1 (d - 1) := by simp; omega
  have hk3 : k + 1 ∈ Finset.Icc 1 (d - 1) := by simp; omega
  obtain ⟨r1, r2, r3, r4, r5⟩ := hreg (k - 1) hk1 u hu
  obtain ⟨s1, s2, s3, s4, s5⟩ := hreg (k + 1) hk3 u (hR1 ▸ hu)
  have e1 : k - 1 + 1 = k := by omega
  have e2 : k - 1 - 1 = k - 2 := by omega
  have e3 : k + 1 - 1 = k := by omega
  have e4 : k + 1 + 1 = k + 2 := by omega
  rw [e1] at r2 r5
  rw [e2] at r3
  rw [e3] at s3
  rw [e4] at s2 s5
  have hsig : sgn odd (k + 1) = - sgn odd k := by
    unfold sgn
    cases h : odd k <;> cases h' : odd (k + 1) <;> simp_all
  rw [hsig, ← sub_eq_add_neg] at s3
  rw [hsig, sub_neg_eq_add] at s4
  have hlam : lam L odd d (k + 1) u = lam L odd d k u := by
    unfold lam
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hQ : ∀ v, Q d roots (k + 1) v = Q d roots (k - 1) v := by
    intro v
    unfold Q
    rw [if_pos (by omega), if_pos (by omega), hR1]
  have hs : ∀ i, sgn odd i ≠ 0 := by
    intro i; unfold sgn; split_ifs <;> norm_num
  unfold eq4_2 at h2
  unfold eq4_4 at h4
  unfold eq4_6
  simp only [hQ, hlam] at h4 s4
  have hs1 := hs (k - 1)
  have hs2 := hs k
  have hs4 := hs (k + 2)
  have key : sgn odd (k - 1) * lam L odd d (k - 1) u / (sgn odd (k + 2) * lam L odd d (k + 2) u)
      = (sgn odd (k - 1) * lam L odd d (k - 1) u / (sgn odd k * lam L odd d k u)) *
        (sgn odd k * lam L odd d k u / (sgn odd (k + 2) * lam L odd d (k + 2) u)) := by
    field_simp
  rw [key, h2, h4]
  field_simp

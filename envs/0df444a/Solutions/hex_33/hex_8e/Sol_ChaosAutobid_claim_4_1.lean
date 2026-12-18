-- Prove2me | solution 1 for ChaosAutobid.claim_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:35:38.273602+00:00
-- url     : https://prove2.me/submissions/289dbe77-5458-48b6-a870-6b6c8f30eb18

import Mathlib
import Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics

namespace ChaosAutobid.E41

lemma key_le (c z : ℝ) (hz : 0 ≤ z) : z * c - z * Real.log z + z ≤ Real.exp c := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · simp; positivity
  · set w := c - Real.log z with hw
    have hzc : z = Real.exp (c - w) := by rw [hw]; simp [Real.exp_log hz]
    have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
    have : z * c - z * Real.log z + z = z * (w + 1) := by rw [hw]; ring
    rw [this, hzc, Real.exp_sub]
    have he : 0 < Real.exp w := Real.exp_pos w
    rw [div_mul_eq_mul_div, div_le_iff₀ he]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le

lemma key_eq (c z : ℝ) (hz : 0 ≤ z) (h : Real.exp c ≤ z * c - z * Real.log z + z) :
    z = Real.exp c := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · simp at h; linarith [Real.exp_pos c]
  · set w := c - Real.log z with hw
    have hzc : z = Real.exp (c - w) := by rw [hw]; simp [Real.exp_log hz]
    by_contra hne
    have hw0 : w ≠ 0 := by
      intro h0; apply hne; rw [hzc, h0, sub_zero]
    have h1 : w + 1 < Real.exp w := Real.add_one_lt_exp hw0
    have : z * c - z * Real.log z + z = z * (w + 1) := by rw [hw]; ring
    rw [this] at h
    have h2 : z * (w + 1) < z * Real.exp w := mul_lt_mul_of_pos_left h1 hz
    have h3 : z * Real.exp w = Real.exp c := by
      rw [hzc, ← Real.exp_add]; ring_nf
    linarith

end ChaosAutobid.E41

open ChaosAutobid in
theorem solution {n : ℕ} (S : System n) (η : ℝ) (hη : 0 < η) (m : Fin n → ℝ)
    (hm : ∀ i, 0 < m i) (i : Fin n) :
    {y : ℝ | 0 ≤ y ∧ ∀ z : ℝ, 0 ≤ z →
        η * z * S.utility m i - z * Real.log z + z * Real.log (m i) + z - m i ≤
          η * y * S.utility m i - y * Real.log y + y * Real.log (m i) + y - m i} =
      {S.entropicStep η m i} := by
  set c := η * S.utility m i + Real.log (m i) with hc
  have hstep : S.entropicStep η m i = Real.exp c := by
    unfold System.entropicStep
    rw [hc, Real.exp_add, Real.exp_log (hm i)]; ring
  have hφ : ∀ z, η * z * S.utility m i - z * Real.log z + z * Real.log (m i) + z - m i =
      (z * c - z * Real.log z + z) - m i := by intro z; rw [hc]; ring
  have hstar : Real.exp c * c - Real.exp c * Real.log (Real.exp c) + Real.exp c = Real.exp c := by
    rw [Real.log_exp]; ring
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hφ, hstep]
  constructor
  · rintro ⟨hy, hmax⟩
    apply ChaosAutobid.E41.key_eq c y hy
    have := hmax (Real.exp c) (Real.exp_pos c).le
    rw [hstar] at this; linarith
  · rintro rfl
    refine ⟨(Real.exp_pos c).le, fun z hz => ?_⟩
    rw [hstar]
    have := ChaosAutobid.E41.key_le c z hz
    linarith

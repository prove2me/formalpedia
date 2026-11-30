-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.explicit_maximal_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:44:44.768157+00:00
-- url     : https://prove2.me/submissions/921cef0d-6235-448e-97b5-96a5e47275ae

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals
import Theorems.hex_b4.hex_d8.Thm_RamanujanLiftTower136_Tower_local_splitting
import Theorems.hex_1c.hex_9d.Thm_RamanujanLiftTower136_Tower_dyadic_splitting

namespace RamanujanLiftTower136.Tower
open Classical Polynomial

lemma selectedRoot_spec {P : ℤ_[2] → Prop} (h : ∃ x, P x) : P (selectedRoot P) := by
  unfold selectedRoot; rw [dif_pos h]; exact h.choose_spec

lemma norm_odd_Zp (k : ℤ) (hk : ¬ (2:ℤ) ∣ k) : ‖(k : ℤ_[2])‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _)
  apply not_lt.1; rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hk

lemma norm_two_Zp : ‖(2 : ℤ_[2])‖ = 1/2 := by
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma mem_span_two_of_norm {z : ℤ_[2]} (h : ‖z‖ < 1) : z ∈ Ideal.span {(2 : ℤ_[2])} := by
  rw [Ideal.mem_span_singleton]; have := (PadicInt.norm_lt_one_iff_dvd z).1 h; exact_mod_cast this

lemma alpha_spec : alpha^2 + 3*alpha - 2 = 0 ∧ alpha ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold alpha
  apply selectedRoot_spec (P := fun x => x^2 + 3*x - 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have h3 : ‖(3 : ℤ_[2])‖ = 1 := by exact_mod_cast norm_odd_Zp 3 (by decide)
  have hn : ‖(X^2 + C 3 * X - C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + C 3 * X - C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [h3, norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa [h3] using hz2

lemma zeta_spec : zeta^2 + zeta + 2 = 0 ∧ zeta ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold zeta
  apply selectedRoot_spec (P := fun x => x^2 + x + 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have hn : ‖(X^2 + X + C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + X + C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa using hz2

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
lemma norm_cover (s t : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ a b : ℤ, |(s - a)^2 + (s - a)*(t - b) - 4*(t - b)^2| < 1 := by
  rcases le_total s (1/2:ℚ) with hx0a | hx0b <;> rcases le_total t (1/2:ℚ) with hy0a | hy0b
  · rcases le_total s (1/4:ℚ) with hx1a | hx1b <;> rcases le_total t (1/4:ℚ) with hy1a | hy1b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hx1a), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy1a), mul_nonneg (sub_nonneg.2 hy1a) (sub_nonneg.2 hy1a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy1b), mul_nonneg (sub_nonneg.2 hy1b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (1/4:ℚ) with hx2a | hx2b <;> rcases le_total t (3/4:ℚ) with hy2a | hy2b
    · rcases le_total s (1/8:ℚ) with hx3a | hx3b <;> rcases le_total t (5/8:ℚ) with hy3a | hy3b
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hx3a), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨-1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy3a), mul_nonneg (sub_nonneg.2 hy3a) (sub_nonneg.2 hy3a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
      · exact ⟨-1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy3b), mul_nonneg (sub_nonneg.2 hy3b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (-1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hs0), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hs0) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hx2a), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy2a), mul_nonneg (sub_nonneg.2 hy2a) (sub_nonneg.2 hy2a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hx0a), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hx0a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 hy2b), mul_nonneg (sub_nonneg.2 hy2b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx4a | hx4b <;> rcases le_total t (1/4:ℚ) with hy4a | hy4b
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hx4a), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 ht0), mul_nonneg (sub_nonneg.2 ht0) (sub_nonneg.2 hy4a), mul_nonneg (sub_nonneg.2 hy4a) (sub_nonneg.2 hy4a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
    · rcases le_total s (7/8:ℚ) with hx5a | hx5b <;> rcases le_total t (3/8:ℚ) with hy5a | hy5b
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx4b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx4b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hx5a), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5a) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨1, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy4b), mul_nonneg (sub_nonneg.2 hy4b) (sub_nonneg.2 hy5a), mul_nonneg (sub_nonneg.2 hy5a) (sub_nonneg.2 hy5a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
      · exact ⟨0, 0, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hx5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hx5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy5b), mul_nonneg (sub_nonneg.2 hy5b) (sub_nonneg.2 hy0a), mul_nonneg (sub_nonneg.2 hy0a) (sub_nonneg.2 hy0a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (0:ℚ))]⟩
  · rcases le_total s (3/4:ℚ) with hx6a | hx6b <;> rcases le_total t (3/4:ℚ) with hy6a | hy6b
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx0b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx0b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hx6a), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6a) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨0, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy0b), mul_nonneg (sub_nonneg.2 hy0b) (sub_nonneg.2 hy6a), mul_nonneg (sub_nonneg.2 hy6a) (sub_nonneg.2 hy6a), sq_nonneg (s - (0:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
    · exact ⟨1, 1, by rw [abs_lt]; push_cast; constructor <;> linarith [mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hx6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hx6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 hy6b), mul_nonneg (sub_nonneg.2 hy6b) (sub_nonneg.2 ht1), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ht1), sq_nonneg (s - (1:ℚ)), sq_nonneg (t - (1:ℚ))]⟩
end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma F_inv_nat' (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq' : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat' 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma omega_integral : IsIntegral ℤ omega := by
  refine ⟨X^2 - X - C 4, ?_, ?_⟩
  · monicity!
  · simp [omega_eq']
    ext <;> simp [pow_two] <;> norm_num

def omegaO : OF := ⟨omega, omega_integral⟩

lemma coe_omegaO : ((omegaO : OF) : F) = ⟨1/2, 1/2⟩ := omega_eq'

lemma norm_isInt (z : OF) : ∃ n : ℤ, ((n : ℚ)) = QuadraticAlgebra.norm (z : F) := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) * star (z : F)) := z.2.mul h1
  rw [← algebraMap_norm_eq_mul_star] at h2
  have h3 : IsIntegral ℤ (QuadraticAlgebra.norm (z : F)) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma norm_ne_zero' (x : F) (hx : x ≠ 0) : QuadraticAlgebra.norm x ≠ 0 := by
  intro h
  have := algebraMap_norm_eq_mul_star x
  rw [h, map_zero] at this
  have hs : star x ≠ 0 := by
    intro h'; apply hx; simpa using congrArg star h'
  exact mul_ne_zero hx hs this.symm


lemma norm_mk (p q : ℚ) : QuadraticAlgebra.norm (⟨p, q⟩ : F) = p^2 - 17*q^2 := by
  rw [norm_def]; simp; ring

lemma coe_lin (A B : ℤ) : (((A : OF) + (B : OF) * omegaO : OF) : F) = ⟨A + B/2, B/2⟩ := by
  push_cast [coe_omegaO]
  ext <;> simp <;> ring

lemma euclid_step (q : F) : ∃ w : OF, |QuadraticAlgebra.norm (q - (w : F))| < 1 := by
  obtain ⟨p, qq⟩ := q
  set s' : ℚ := p - qq
  set t' : ℚ := 2*qq
  obtain ⟨a, b, hab⟩ := norm_cover (s' - ⌊s'⌋) (t' - ⌊t'⌋) (by linarith [Int.floor_le s'])
    (by linarith [Int.lt_floor_add_one s']) (by linarith [Int.floor_le t'])
    (by linarith [Int.lt_floor_add_one t'])
  refine ⟨((⌊s'⌋ + a : ℤ) : OF) + ((⌊t'⌋ + b : ℤ) : OF) * omegaO, ?_⟩
  rw [coe_lin]
  have : (⟨p, qq⟩ - ⟨((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2, ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ : F)
      = ⟨p - (((⌊s'⌋ + a : ℤ) : ℚ) + ((⌊t'⌋ + b : ℤ) : ℚ)/2), qq - ((⌊t'⌋ + b : ℤ) : ℚ)/2⟩ := by
    ext <;> simp
  rw [this, norm_mk]
  convert hab using 2
  simp only [s', t']; push_cast; ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

noncomputable def intNorm (z : OF) : ℤ := (norm_isInt z).choose
lemma intNorm_spec (z : OF) : ((intNorm z : ℤ) : ℚ) = QuadraticAlgebra.norm (z : F) :=
  (norm_isInt z).choose_spec

lemma natAbs_intNorm (z : OF) : (((intNorm z).natAbs : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)| := by
  rw [Nat.cast_natAbs, Int.cast_abs, intNorm_spec]

lemma principal_of_ne_bot (I : Ideal OF) (hI : I ≠ ⊥) : ∃ y : OF, y ≠ 0 ∧ I = Ideal.span {y} := by
  have hex : ∃ n : ℕ, ∃ y ∈ I, y ≠ 0 ∧ (intNorm y).natAbs = n := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, y, hy, hy0, rfl⟩
  obtain ⟨y, hyI, hy0, hyn⟩ := Nat.find_spec hex
  refine ⟨y, hy0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 hyI)⟩
  intro x hx
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  obtain ⟨w, hw⟩ := euclid_step ((x : F) / (y : F))
  have hz : x - w * y ∈ I := I.sub_mem hx (I.mul_mem_left w hyI)
  by_cases hz0 : x - w * y = 0
  · rw [Ideal.mem_span_singleton']; exact ⟨w, by linear_combination -hz0⟩
  · exfalso
    have hlt : (intNorm (x - w * y)).natAbs < Nat.find hex := by
      rw [← hyn]
      have hzF : ((x - w * y : OF) : F) = (y : F) * ((x : F) / (y : F) - (w : F)) := by
        push_cast; field_simp
      have : (((intNorm (x - w * y)).natAbs : ℕ) : ℚ) < (((intNorm y).natAbs : ℕ) : ℚ) := by
        rw [natAbs_intNorm, natAbs_intNorm, hzF, map_mul, abs_mul]
        have hpos : 0 < |QuadraticAlgebra.norm (y : F)| := abs_pos.2 (norm_ne_zero' _ hyF)
        calc |QuadraticAlgebra.norm (y : F)| * |QuadraticAlgebra.norm ((x : F) / (y : F) - (w : F))|
            < |QuadraticAlgebra.norm (y : F)| * 1 := by gcongr
          _ = _ := mul_one _
      exact_mod_cast this
    exact Nat.find_min hex hlt ⟨_, hz, hz0, rfl⟩


lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma tauPlus_mul (x y : F) : tauPlus (x * y) = tauPlus x * tauPlus y := by
  unfold tauPlus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tauMinus_mul (x y : F) : tauMinus (x * y) = tauMinus x * tauMinus y := by
  unfold tauMinus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq

lemma tau_prod (x : F) : tauPlus x * tauMinus x = ((QuadraticAlgebra.norm x : ℚ) : ℝ) := by
  unfold tauPlus tauMinus; rw [norm_def]; push_cast
  linear_combination (-((x.im : ℝ) * x.im)) * sqrt17_sq

lemma tau_mk (a b : ℚ) : tauPlus (⟨a, b⟩ : F) = a + b * Real.sqrt 17 ∧
    tauMinus (⟨a, b⟩ : F) = a - b * Real.sqrt 17 := ⟨rfl, rfl⟩

lemma four_lt_sqrt17 : (4 : ℝ) < Real.sqrt 17 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

noncomputable def epsO : OF := ((3 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO
noncomputable def epsInv : OF := ((-5 : ℤ) : OF) + ((2 : ℤ) : OF) * omegaO

lemma coe_epsO : ((epsO : OF) : F) = ⟨4, 1⟩ := by
  unfold epsO; rw [coe_lin]; ext <;> norm_num

lemma coe_epsInv : ((epsInv : OF) : F) = ⟨-4, 1⟩ := by
  unfold epsInv; rw [coe_lin]; ext <;> norm_num

lemma epsO_unit : IsUnit epsO := by
  have h : epsO * epsInv = 1 := by
    apply NumberField.RingOfIntegers.ext
    push_cast [coe_epsO, coe_epsInv]
    ext <;> simp <;> norm_num
  exact ⟨⟨epsO, epsInv, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma idealAsModule_span (y u : OF) (hu : IsUnit u) :
    idealAsModule (Ideal.span {y}) = principalIdeal ((u : F) * (y : F)) := by
  unfold idealAsModule principalIdeal
  have h1 : (algebraMap OF F '' (Ideal.span {y} : Set OF)) =
      (Algebra.linearMap OF F) '' (Submodule.span OF {y} : Set OF) := rfl
  rw [h1, Submodule.span_image, Submodule.span_eq, Submodule.map_span, Set.image_singleton]
  have h2 : (u : F) * (y : F) = u • (Algebra.linearMap OF F y) := by
    rw [Algebra.smul_def]; rfl
  rw [h2, Submodule.span_singleton_smul_eq hu]

theorem ncn_one : narrowClassOne := by
  intro I hI
  obtain ⟨y, hy0, rfl⟩ := principal_of_ne_bot I hI
  have hyF : (y : F) ≠ 0 := by
    intro h; apply hy0; exact_mod_cast h
  have hN : tauPlus (y : F) * tauMinus (y : F) ≠ 0 := by
    rw [tau_prod]; exact_mod_cast norm_ne_zero' _ hyF
  have hp : tauPlus (y : F) ≠ 0 := left_ne_zero_of_mul hN
  have hm : tauMinus (y : F) ≠ 0 := right_ne_zero_of_mul hN
  have hs := four_lt_sqrt17
  rcases hp.lt_or_gt with hp | hp <;> rcases hm.lt_or_gt with hm | hm
  · refine ⟨((-1 : OF) : F) * (y : F), ?_, idealAsModule_span y (-1) isUnit_one.neg⟩
    have e : ((-1 : OF) : F) = ⟨-1, 0⟩ := by push_cast; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((-epsO : OF) : F) * (y : F), ?_, idealAsModule_span y (-epsO) epsO_unit.neg⟩
    have e : ((-epsO : OF) : F) = ⟨-4, -1⟩ := by push_cast [coe_epsO]; ext <;> simp
    rw [e]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((epsO : OF) : F) * (y : F), ?_, idealAsModule_span y epsO epsO_unit⟩
    rw [coe_epsO]; constructor
    · rw [tauPlus_mul, (tau_mk _ _).1]; push_cast; nlinarith
    · rw [tauMinus_mul, (tau_mk _ _).2]; push_cast; nlinarith
  · refine ⟨((1 : OF) : F) * (y : F), ?_, idealAsModule_span y 1 isUnit_one⟩
    rw [show ((1 : OF) : F) = 1 from rfl, one_mul]; exact ⟨hp, hm⟩

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma int_of_17sq (q : ℚ) (K : ℤ) (h : 17 * q^2 = K) : ∃ k : ℤ, (k : ℚ) = q := by
  have hI : IsIntegral ℤ (17 * q) := by
    have e : (17 * q)^2 = algebraMap ℤ ℚ (17 * K) := by
      simp; linear_combination 17 * h
    exact IsIntegral.of_pow (n := 2) two_pos (by rw [e]; exact isIntegral_algebraMap)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hI
  simp at hk
  have hk2 : k^2 = 17 * K := by
    have : ((k^2 : ℤ) : ℚ) = ((17 * K : ℤ) : ℚ) := by push_cast; rw [hk, ← h]; ring
    exact_mod_cast this
  have hd : (17 : ℤ) ∣ k := by
    have hp : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
    exact hp.dvd_of_dvd_pow (n := 2) ⟨K, hk2⟩
  obtain ⟨j, rfl⟩ := hd
  exact ⟨j, by push_cast at hk; linarith⟩

lemma trace_isInt (z : OF) : ∃ m : ℤ, (m : ℚ) = 2 * (z : F).re := by
  have h1 : IsIntegral ℤ (star (z : F)) :=
    z.2.map (RingHom.toIntAlgHom (starRingEnd F))
  have h2 : IsIntegral ℤ ((z : F) + star (z : F)) := z.2.add h1
  have he : (z : F) + star (z : F) = algebraMap ℚ F (2 * (z : F).re) := by
    ext <;> simp <;> ring
  rw [he] at h2
  have h3 : IsIntegral ℤ (2 * (z : F).re) := by
    have hinj : Function.Injective (RingHom.toIntAlgHom (algebraMap ℚ F)) :=
      (algebraMap ℚ F).injective
    exact (isIntegral_algHom_iff _ hinj).mp h2
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨n, by simpa using hn⟩

lemma OF_coords (z : OF) : ∃ u v : ℤ, (z : F) = ⟨u + v/2, v/2⟩ := by
  obtain ⟨m, hm⟩ := trace_isInt z
  obtain ⟨n, hn⟩ := norm_isInt z
  rw [norm_def] at hn; simp at hn
  obtain ⟨k, hk⟩ := int_of_17sq (2 * (z : F).im) (m^2 - 4*n) (by push_cast; rw [hm, hn]; ring)
  have hrel : m^2 - 17 * k^2 = 4 * n := by
    have : ((m^2 - 17*k^2 : ℤ) : ℚ) = ((4*n : ℤ) : ℚ) := by push_cast; rw [hm, hk, hn]; ring
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j := by
    rcases Int.emod_two_eq_zero_or_one (m - k) with h | h
    · exact ⟨(m - k) / 2, by omega⟩
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, m - k = 2 * j + 1 := ⟨(m - k) / 2, by omega⟩
      have hm' : m = k + 2*j + 1 := by omega
      subst hm'
      have h' : 4*(j*k + j^2 + j - 4*k^2) + 2*k + 1 = 4*n := by linear_combination hrel
      generalize j*k + j^2 + j - 4*k^2 = A at h'
      omega
  refine ⟨j, k, ?_⟩
  ext
  · simp; have : (m : ℚ) - k = 2 * j := by exact_mod_cast hj
    linarith
  · simp; linarith


noncomputable def cu (z : OF) : ℤ := (OF_coords z).choose
noncomputable def cv (z : OF) : ℤ := (OF_coords z).choose_spec.choose
lemma c_spec (z : OF) : (z : F) = ⟨cu z + cv z / 2, cv z / 2⟩ :=
  (OF_coords z).choose_spec.choose_spec

lemma coords_eq (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u ∧ cv z = v := by
  have h' := (c_spec z).symm.trans h
  rw [QuadraticAlgebra.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have e2 : (cv z : ℚ) = v := by linarith
  have e1 : (cu z : ℚ) = u := by linarith
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

lemma coe_mk_OF (u v : ℤ) : (((u : OF) + (v : OF) * omegaO : OF) : F) = ⟨u + v/2, v/2⟩ := by
  rw [coe_lin]

lemma OF_eq_lin (z : OF) : z = (cu z : OF) + (cv z : OF) * omegaO := by
  apply NumberField.RingOfIntegers.ext; rw [coe_lin, c_spec]

lemma cu_add (z w : OF) : cu (z + w) = cu z + cu w ∧ cv (z + w) = cv z + cv w := by
  apply coords_eq; rw [show ((z + w : OF) : F) = (z : F) + (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_mul (z w : OF) : cu (z * w) = cu z * cu w + 4 * cv z * cv w ∧
    cv (z * w) = cu z * cv w + cv z * cu w + cv z * cv w := by
  apply coords_eq; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, c_spec z, c_spec w]
  ext <;> simp <;> ring

lemma cu_one : cu 1 = 1 ∧ cv 1 = 0 := by
  apply coords_eq; ext <;> simp

lemma cu_zero : cu 0 = 0 ∧ cv 0 = 0 := by
  apply coords_eq; ext <;> simp

noncomputable def toZMod (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) : OF →+* ZMod p where
  toFun z := (cu z : ZMod p) + (cv z : ZMod p) * s
  map_one' := by simp [cu_one.1, cu_one.2]
  map_zero' := by simp [cu_zero.1, cu_zero.2]
  map_add' z w := by simp [(cu_add z w).1, (cu_add z w).2]; ring
  map_mul' z w := by
    simp [(cu_mul z w).1, (cu_mul z w).2]
    linear_combination (-(cv z : ZMod p) * cv w) * hs

lemma toZMod_apply (p : ℕ) (s : ZMod p) (hs : s^2 - s - 4 = 0) (z : OF) :
    toZMod p s hs z = (cu z : ZMod p) + (cv z : ZMod p) * s := rfl

lemma norm_coords (z : OF) : QuadraticAlgebra.norm (z : F) = (cu z)^2 + cu z * cv z - 4 * (cv z)^2 := by
  rw [c_spec z, norm_mk]; ring

lemma isUnit_of_mul_one (z w : OF) (h : z * w = 1) : IsUnit z :=
  ⟨⟨z, w, h, by rw [mul_comm]; exact h⟩, rfl⟩

lemma isUnit_of_norm (z : OF) (h : QuadraticAlgebra.norm (z : F) = 1 ∨ QuadraticAlgebra.norm (z : F) = -1) :
    IsUnit z := by
  let w : OF := ((cu z + cv z : ℤ) : OF) + ((-cv z : ℤ) : OF) * omegaO
  have hw : (z : F) * (w : F) = ⟨QuadraticAlgebra.norm (z : F), 0⟩ := by
    rw [norm_coords, coe_lin, c_spec z]; ext <;> simp <;> ring
  rcases h with h | h
  · refine isUnit_of_mul_one z w ?_
    apply NumberField.RingOfIntegers.ext; rw [show ((z * w : OF) : F) = (z : F) * (w : F) from rfl, hw, h]; rfl
  · refine isUnit_of_mul_one z (-w) ?_
    apply NumberField.RingOfIntegers.ext
    rw [show ((z * -w : OF) : F) = -((z : F) * (w : F)) by push_cast; ring, hw, h]
    ext <;> simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical IsDedekindDomain WithZero QuadraticAlgebra

noncomputable def cu4 : OF →+* ZMod 4 where
  toFun z := (cu z : ZMod 4)
  map_one' := by simp [cu_one.1]
  map_mul' z w := by
    rw [(cu_mul z w).1]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl]; ring
  map_zero' := by simp [cu_zero.1]
  map_add' z w := by rw [(cu_add z w).1]; push_cast; ring

noncomputable def cu2 : OF →+* ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp cu4

lemma cu2_apply (z : OF) : cu2 z = (cu z : ZMod 2) := by
  simp [cu2, cu4]

lemma cu_of_coe (z : OF) (u v : ℤ) (h : (z : F) = ⟨u + v/2, v/2⟩) : cu z = u := (coords_eq z u v h).1

lemma coe_two_OF : ((2 : OF) : F) = 2 := by
  rw [show ((2:OF):F) = algebraMap OF F 2 from rfl, map_ofNat]
lemma coe_alg (x : OF) : algebraMap OF F x = (x : F) := rfl
lemma cu_two : cu (2 : OF) = 2 := cu_of_coe _ 2 0 (by rw [coe_two_OF]; ext <;> simp [re_ofNat, im_ofNat])
lemma cu_omegaO : cu omegaO = 0 := cu_of_coe _ 0 1 (by rw [coe_omegaO]; ext <;> simp)

noncomputable def etaQ : OF := 2 - omegaO

lemma coe_etaQ : ((etaQ : OF) : F) = ⟨3/2, -1/2⟩ := by
  unfold etaQ; push_cast [coe_omegaO, coe_two_OF]; ext <;> norm_num [re_ofNat, im_ofNat]

lemma cu_etaQ : cu etaQ = 2 := cu_of_coe _ 2 (-1) (by rw [coe_etaQ]; ext <;> norm_num)

lemma two_mem_Q : (2 : OF) ∈ Q := Ideal.subset_span (Or.inl (by rw [coe_alg, coe_two_OF]))
lemma omegaO_mem_Q : omegaO ∈ Q := Ideal.subset_span (Or.inr (by rw [coe_alg, coe_omegaO, omega_eq']))

lemma mem_Q_iff (z : OF) : z ∈ Q ↔ cu2 z = 0 := by
  constructor
  · intro hz
    have hle : Q ≤ RingHom.ker cu2 := by
      unfold Q; rw [Ideal.span_le]
      rintro x (hx | hx) <;> simp only [SetLike.mem_coe, RingHom.mem_ker, cu2_apply]
      · rw [cu_of_coe x 2 0 (by rw [← coe_alg, hx]; ext <;> simp [re_ofNat, im_ofNat])]; rfl
      · rw [cu_of_coe x 0 1 (by rw [← coe_alg, hx, omega_eq']; ext <;> simp)]; rfl
    exact hle hz
  · intro hz
    rw [cu2_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨k, hk⟩ := hz
    rw [OF_eq_lin z, hk]; push_cast
    exact Q.add_mem (Q.mul_mem_right _ two_mem_Q) (Q.mul_mem_left _ omegaO_mem_Q)

lemma Q_eq_span : Q = Ideal.span {etaQ} := by
  apply le_antisymm
  · unfold Q; rw [Ideal.span_le]
    rintro x (hx | hx) <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    · refine ⟨-(1 + omegaO), ?_⟩
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, hx,
        map_mul, map_neg, map_add, map_one, coe_alg, coe_alg, coe_etaQ, coe_omegaO]
      ext <;> norm_num [re_ofNat, im_ofNat]
    · refine ⟨-(2 + omegaO), ?_⟩
      apply NumberField.RingOfIntegers.ext
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, hx,
        omega_eq', map_mul, map_neg, map_add, coe_alg, coe_alg, coe_alg, coe_etaQ, coe_omegaO, coe_two_OF]
      ext <;> norm_num [re_ofNat, im_ofNat]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_Q_iff, cu2_apply, cu_etaQ]; rfl

lemma two_not_mem_Q2 : (2 : OF) ∉ Q ^ 2 := by
  rw [Q_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  rintro ⟨a, ha⟩
  have h := congrArg cu4 ha
  rw [map_mul, map_pow] at h
  have e1 : cu4 etaQ = 2 := by simp [cu4, cu_etaQ]
  have e2 : cu4 2 = 2 := by simp [cu4, cu_two]
  rw [e1, e2] at h
  revert h; generalize cu4 a = A; revert A; decide

/-- Discreteness of `ℤᵐ⁰`. -/
lemma le_exp_neg_one {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  have hne : (exp (-1 : ℤ) : ℤᵐ⁰) ≠ 0 := exp_ne_zero
  rw [← lt_mul_exp_iff_le hne, ← exp_add]; simpa using h

section
variable (R : Place)

lemma v_coe (k : F) : Valued.v (algebraMap F (LocalField R) k) = R.valuation F k := by
  rw [HeightOneSpectrum.algebraMap_adicCompletion]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' R k

lemma v_two : Valued.v (2 : LocalField R) = R.intValuation (2 : OF) := by
  rw [show (2 : LocalField R) = algebraMap F (LocalField R) (algebraMap OF F 2) by
    rw [map_ofNat, map_ofNat], v_coe,
    HeightOneSpectrum.valuation_of_algebraMap]

lemma intVal_eq_exp (z : OF) (hz : z ≠ 0) : ∃ n : ℕ, R.intValuation z = exp (-(n : ℤ)) := by
  have h0 := R.intValuation_ne_zero z hz
  have h1 := R.intValuation_le_one z
  have hl : log (R.intValuation z) ≤ 0 := by
    rw [log_le_iff_le_exp h0]; simpa using h1
  refine ⟨(-(log (R.intValuation z))).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log h0]

variable {R}

lemma descend (hR : R.asIdeal = Q) (z : OF) (n : ℕ) (hz : R.intValuation z = exp (-(n : ℤ))) :
    ∃ z', z = etaQ ^ n * z' ∧ z' ∉ Q := by
  have hmem : z ∈ Q ^ n := by
    rw [← hR]; exact (R.intValuation_le_pow_iff_mem z n).1 (le_of_eq hz)
  rw [Q_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hmem
  obtain ⟨z', hz'⟩ := hmem
  refine ⟨z', by rw [← hz', mul_comm], fun hq => ?_⟩
  have : z ∈ R.asIdeal ^ (n + 1) := by
    rw [hR, pow_succ, ← hz', mul_comm z']
    exact Ideal.mul_mem_mul (by rw [Q_eq_span, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) hq
  have h2 := (R.intValuation_le_pow_iff_mem z (n + 1)).2 this
  rw [hz, exp_le_exp] at h2; push_cast at h2; omega

lemma res_F (hR : R.asIdeal = Q) (k : F) (hk : R.valuation F k = 1) : R.valuation F (k - 1) < 1 := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := OF) k
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF : algebraMap OF F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective OF F)).2 hy0
  have hyv := R.intValuation_ne_zero y hy0
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    div_eq_one_iff_eq hyv] at hk
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hk; exact hyv hk.symm
  obtain ⟨n, hn⟩ := intVal_eq_exp R y hy0
  obtain ⟨x', rfl, hx'⟩ := descend hR x n (hk.trans hn)
  obtain ⟨y', rfl, hy'⟩ := descend hR y n hn
  have hdiff : x' - y' ∈ Q := by
    rw [mem_Q_iff] at hx' hy' ⊢
    rw [map_sub]
    revert hx' hy'; generalize cu2 x' = A; generalize cu2 y' = B; revert A B; decide
  have hmem : etaQ ^ n * x' - etaQ ^ n * y' ∈ R.asIdeal ^ (n + 1) := by
    rw [hR, ← mul_sub, pow_succ]
    exact Ideal.mul_mem_mul (by rw [Q_eq_span, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _) hdiff
  have hle := (R.intValuation_le_pow_iff_mem _ (n + 1)).2 hmem
  rw [show algebraMap OF F (etaQ ^ n * x') / algebraMap OF F (etaQ ^ n * y') - 1 =
      algebraMap OF F (etaQ ^ n * x' - etaQ ^ n * y') / algebraMap OF F (etaQ ^ n * y') by
    rw [map_sub]; field_simp]
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    div_lt_one₀ (zero_lt_iff.2 hyv), hn]
  exact lt_of_le_of_lt hle (by rw [exp_lt_exp]; push_cast; omega)

lemma res_C (hR : R.asIdeal = Q) (a : LocalField R) (ha : Valued.v a = 1) :
    Valued.v (a - 1) < 1 := by
  set S : Set (LocalField R) := {y | Valued.v (y - a) < 1}
  have hopen : IsOpen S := by
    have h1 : IsOpen {x : LocalField R | Valued.v x < 1} := by
      have := @Valued.isOpen_ball (LocalField R) _ ℤᵐ⁰ _ _ 1
      convert this using 2
      funext x; exact propext (Valuation.restrict_lt_one_iff (Valued.v : Valuation (LocalField R) ℤᵐ⁰)).symm
    exact h1.preimage (continuous_id.sub continuous_const)
  have hne : S.Nonempty := ⟨a, by simp [S]⟩
  obtain ⟨k, hk⟩ := (HeightOneSpectrum.denseRange_algebraMap (K := F) (v := R)).exists_mem_open hopen hne
  have hk1 : Valued.v (algebraMap F (LocalField R) k) = 1 := by
    rw [← ha]; exact Valuation.map_eq_of_sub_lt _ (by rw [ha]; exact hk)
  rw [v_coe] at hk1
  have h2 := res_F hR k hk1
  rw [← v_coe, map_sub, map_one] at h2
  have : a - 1 = (a - algebraMap F (LocalField R) k) + (algebraMap F (LocalField R) k - 1) := by ring
  rw [this]
  refine Valuation.map_add_lt _ ?_ h2
  rw [Valuation.map_sub_swap]; exact hk
end

lemma v2_facts (R : Place) (hR : R.asIdeal = Q) :
    Valued.v (2 : LocalField R) ≤ exp (-1) ∧ ¬ Valued.v (2 : LocalField R) ≤ exp (-2) := by
  rw [v_two]
  constructor
  · have := (R.intValuation_le_pow_iff_mem (2 : OF) 1).2 (by rw [hR, pow_one]; exact two_mem_Q)
    simpa using this
  · intro h
    have := (R.intValuation_le_pow_iff_mem (2 : OF) 2).1 (by simpa using h)
    rw [hR] at this; exact two_not_mem_Q2 this

lemma sq_lt_one' {x : ℤᵐ⁰} (h : x < 1) : x * x < 1 :=
  calc x * x ≤ x * 1 := mul_le_mul' le_rfl h.le
    _ = x := mul_one x
    _ < 1 := h
lemma mul_le_self' {x y : ℤᵐ⁰} (h : y ≤ 1) : x * y ≤ x :=
  calc x * y ≤ x * 1 := mul_le_mul' le_rfl h
    _ = x := mul_one x

lemma unit_case1 (R : Place) (hR : R.asIdeal = Q) (x s : LocalField R) (hx : Valued.v x = 1)
    (hs : Valued.v s < 1) (h : x * (1 - x) = 1 + s) : False := by
  have hu := res_C hR x hx
  set u := x - 1
  have e : 1 + (u + u * u) = -s := by simp only [u]; linear_combination -h
  have h1 : Valued.v (1 + (u + u * u)) = 1 :=
    Valuation.map_one_add_of_lt _ (Valuation.map_add_lt _ hu (by rw [map_mul]; exact sq_lt_one' hu))
  rw [e, Valuation.map_neg] at h1
  exact (lt_irrefl (1 : ℤᵐ⁰)) (h1 ▸ hs)

theorem dyadic_obstruction (R : Place) (hR : R.asIdeal = Q) (m : ℕ) (hm : 2 ≤ m)
    (M : Matrix (Fin 2) (Fin 2) (LocalField R)) (hM : M ∈ localStandard R m)
    (t : ℤ) (ht : t = -1 ∨ t = 0 ∨ t = 1)
    (htr : M 0 0 + M 1 1 = (t : LocalField R)) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) : False := by
  obtain ⟨hent, c, hc⟩ := hM
  obtain ⟨h2le, h2not⟩ := v2_facts R hR
  have hv2 : Valued.v (2 : LocalField R) < 1 :=
    lt_of_le_of_lt h2le (by rw [← exp_zero, exp_lt_exp]; norm_num)
  have hvle : ∀ i j, Valued.v (M i j) ≤ 1 := fun i j => hent i j
  set a := M 0 0
  set d := M 1 1
  set s' : LocalField R := M 0 1 * 2 ^ (m - 2) * (c : LocalField R)
  have hs'1 : Valued.v s' ≤ 1 := by
    simp only [s', map_mul, map_pow]
    exact mul_le_one' (mul_le_one' (hvle 0 1) (pow_le_one' hv2.le _)) c.2
  have hdet' : a * d = 1 + 4 * s' := by
    have h4 : (2 : LocalField R) ^ m = 4 * 2 ^ (m - 2) := by
      rw [show m = (m - 2) + 2 by omega, pow_add]; norm_num [mul_comm]
    rw [hc, h4] at hdet; simp only [s']; linear_combination hdet
  have hv4 : Valued.v (4 * s') < 1 := by
    rw [map_mul, show (4 : LocalField R) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_self' hs'1) (sq_lt_one' hv2)
  have hva : Valued.v a = 1 := by
    have h1 : Valued.v a * Valued.v d = 1 := by
      rw [← map_mul, hdet']; exact Valuation.map_one_add_of_lt _ hv4
    apply le_antisymm (hvle 0 0)
    rw [← h1]; exact mul_le_self' (hvle 1 1)
  rcases ht with rfl | rfl | rfl
  · -- t = -1
    apply unit_case1 R hR (-a) (4 * s') (by rw [Valuation.map_neg]; exact hva) hv4
    have : d = -1 - a := by push_cast at htr; linear_combination htr
    rw [← hdet', this]; ring
  · -- t = 0
    have hd : d = -a := by push_cast at htr; linear_combination htr
    have hu := res_C hR a hva
    set u := a - 1
    have e : u * u = 2 * (-(1 + (u + 2 * s'))) := by
      simp only [u]; rw [hd] at hdet'; linear_combination -hdet'
    have hw : Valued.v (-(1 + (u + 2 * s'))) = 1 := by
      rw [Valuation.map_neg]
      apply Valuation.map_one_add_of_lt
      apply Valuation.map_add_lt _ hu
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_self' hs'1) hv2
    have h3 : Valued.v u * Valued.v u = Valued.v (2 : LocalField R) := by
      rw [← map_mul, e, map_mul, hw, mul_one]
    apply h2not
    rw [← h3]
    have hu1 := le_exp_neg_one hu
    calc Valued.v u * Valued.v u ≤ exp (-1) * exp (-1) := mul_le_mul' hu1 hu1
      _ = exp (-2) := by rw [← exp_add]; norm_num
  · -- t = 1
    apply unit_case1 R hR a (4 * s') hva hv4
    have : d = 1 - a := by push_cast at htr; linear_combination htr
    rw [← hdet', this]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra Polynomial

lemma nrd_eq_zero' {y : D} (h : nrd y = 0) : y = 0 := by
  have h1 := congrArg QuadraticAlgebra.re h
  simp [nrd, pow_two] at h1
  have s1 := mul_self_nonneg y.re.re
  have s2 := mul_self_nonneg y.re.im
  have s3 := mul_self_nonneg y.imI.re
  have s4 := mul_self_nonneg y.imI.im
  have s5 := mul_self_nonneg y.imJ.re
  have s6 := mul_self_nonneg y.imJ.im
  have s7 := mul_self_nonneg y.imK.re
  have s8 := mul_self_nonneg y.imK.im
  have a1 : y.re.re = 0 := by nlinarith
  have a2 : y.re.im = 0 := by nlinarith
  have a3 : y.imI.re = 0 := by nlinarith
  have a4 : y.imI.im = 0 := by nlinarith
  have a5 : y.imJ.re = 0 := by nlinarith
  have a6 : y.imJ.im = 0 := by nlinarith
  have a7 : y.imK.re = 0 := by nlinarith
  have a8 : y.imK.im = 0 := by nlinarith
  ext <;> simp [a1, a2, a3, a4, a5, a6, a7, a8]

lemma nrd_mul'' (x y : D) : nrd (x * y) = nrd x * nrd y := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

instance D_noZeroDivisors : NoZeroDivisors D where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have := congrArg nrd h
    rw [nrd_mul''] at this
    have h0 : nrd (0 : D) = 0 := by simp [nrd]
    rw [h0] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (nrd_eq_zero' h)
    · exact Or.inr (nrd_eq_zero' h)

instance D_isDomain : IsDomain D := NoZeroDivisors.to_isDomain D

/-- Every element of `D` satisfies its reduced characteristic polynomial. -/
lemma quat_rel (x : D) : x * x - (trd x) • x + (nrd x) • (1 : D) = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [trd, nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, pow_two] <;> ring

lemma isIntegral_of_smul_mem_D (N : Submodule ℤ D) (hN : N ≠ ⊥) (hN' : N.FG) (x : D)
    (hx : ∀ n ∈ N, x * n ∈ N) : IsIntegral ℤ x := by
  let A' : Subalgebra ℤ D :=
    { carrier := { x | ∀ n ∈ N, x * n ∈ N }
      mul_mem' := fun {a b} ha hb n hn => by rw [mul_assoc]; exact ha _ (hb _ hn)
      one_mem' := fun n hn => by rw [one_mul]; exact hn
      add_mem' := fun {a b} ha hb n hn => by rw [add_mul]; exact N.add_mem (ha _ hn) (hb _ hn)
      zero_mem' := fun n _hn => by rw [zero_mul]; exact N.zero_mem
      algebraMap_mem' := fun r n hn => by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact N.smul_mem r hn }
  let f : A' →ₐ[ℤ] Module.End ℤ N :=
    AlgHom.ofLinearMap
      { toFun := fun x => ((LinearMap.mulLeft ℤ (x : D)).restrict (p := N) (q := N) x.prop)
        map_add' := by intro x y; refine LinearMap.ext fun n => Subtype.ext ?_; exact add_mul _ _ _
        map_smul' := by intro r s; refine LinearMap.ext fun n => Subtype.ext ?_; exact smul_mul_assoc _ _ _ }
      (by refine LinearMap.ext fun n => Subtype.ext ?_; exact one_mul _)
      (by intro x y; refine LinearMap.ext fun n => Subtype.ext ?_; exact mul_assoc _ _ _)
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a ∈ N, a ≠ (0 : D) := by
    by_contra! h'
    apply hN
    rwa [eq_bot_iff]
  have : Function.Injective f := by
    change Function.Injective f.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro s hs
    have : (s : D) * a = 0 := congr_arg Subtype.val (LinearMap.congr_fun hs ⟨a, ha₁⟩)
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_right ha₂)
  change IsIntegral ℤ (A'.val ⟨x, hx⟩)
  rw [isIntegral_algHom_iff A'.val Subtype.val_injective, ← isIntegral_algHom_iff f this]
  have : Module.Finite ℤ N := by rwa [Module.Finite.iff_fg]
  apply Algebra.IsIntegral.isIntegral

lemma isIntegral_of_stable (L : Submodule OF D) (hfg : L.FG) (hne : L ≠ ⊥) (x : D)
    (hx : ∀ y ∈ L, x * y ∈ L) : IsIntegral ℤ x := by
  have hfg' : (L.restrictScalars ℤ).FG := hfg.restrictScalars
  have hne' : L.restrictScalars ℤ ≠ ⊥ := by
    intro h; apply hne; rw [eq_bot_iff]; intro y hy
    have : y ∈ L.restrictScalars ℤ := hy
    rw [h] at this; exact this
  exact isIntegral_of_smul_mem_D (L.restrictScalars ℤ) hne' hfg' x (fun y hy => hx y hy)

lemma mem_OF_of_isIntegral (c : F) (h : IsIntegral ℤ c) : ∃ w : OF, (w : F) = c :=
  ⟨⟨c, h⟩, rfl⟩


lemma algebraMap_FD_inj : Function.Injective (algebraMap F D) := by
  intro a b h; have := congrArg QuaternionAlgebra.re h; simpa using this

lemma trd_nrd_integral (x : D) (hx : IsIntegral ℤ x) :
    (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x) := by
  by_cases hsc : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · obtain ⟨hI, hJ, hK⟩ := hsc
    have hxs : x = algebraMap F D x.re := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [hI, hJ, hK]
    have hre : IsIntegral ℤ x.re := by
      rw [hxs] at hx
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F D) algebraMap_FD_inj).1 hx
    obtain ⟨w, hw⟩ := mem_OF_of_isIntegral _ hre
    refine ⟨⟨2 * w, ?_⟩, ⟨w * w, ?_⟩⟩
    · rw [show ((2 * w : OF) : F) = 2 * (w : F) from by
        rw [show ((2 * w : OF) : F) = algebraMap OF F (2 * w) from rfl, map_mul, map_ofNat], hw]; rfl
    · rw [show ((w * w : OF) : F) = (w : F) * (w : F) by push_cast; ring, hw]; simp [nrd, hI, hJ, hK, pow_two]
  · obtain ⟨f, hfm, hf0⟩ := hx
    set g : F[X] := X ^ 2 - C (trd x) * X + C (nrd x) with hg
    have hgm : g.Monic := by
      rw [hg]; monicity!
    have hgx : aeval x g = 0 := by
      rw [hg]; simp only [map_add, map_sub, map_mul, aeval_X_pow, aeval_C, aeval_X]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, pow_two]
      exact quat_rel x
    have hfx : aeval x (f.map (algebraMap ℤ F)) = 0 := by
      rw [aeval_map_algebraMap]; exact hf0
    set r := (f.map (algebraMap ℤ F)) %ₘ g with hr
    have hrx : aeval x r = 0 := by
      have e := modByMonic_add_div (f.map (algebraMap ℤ F)) g
      have := congrArg (aeval x) e
      rw [map_add, map_mul, hgx, zero_mul, add_zero, hfx] at this
      exact this
    have hrdeg : r.degree ≤ 1 := by
      have hgd : g.degree = 2 := by rw [hg]; compute_degree!
      have : r.degree < 2 := by rw [← hgd, hr]; exact degree_modByMonic_lt _ hgm
      exact Order.le_of_lt_succ this
    have hrlin := eq_X_add_C_of_degree_le_one hrdeg
    have hcoef : r.coeff 1 = 0 ∧ r.coeff 0 = 0 := by
      rw [hrlin] at hrx
      simp only [map_add, map_mul, aeval_C, aeval_X] at hrx
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hrx
      have hI := congrArg QuaternionAlgebra.imI hrx
      have hJ := congrArg QuaternionAlgebra.imJ hrx
      have hK := congrArg QuaternionAlgebra.imK hrx
      have hR := congrArg QuaternionAlgebra.re hrx
      simp at hI hJ hK hR
      have h1 : r.coeff 1 = 0 := by
        by_contra h1
        apply hsc
        exact ⟨hI.resolve_left h1, hJ.resolve_left h1, hK.resolve_left h1⟩
      refine ⟨h1, ?_⟩
      rw [h1] at hR; simpa using hR
    have hr0 : r = 0 := by rw [hrlin, hcoef.1, hcoef.2]; simp
    have hdvd : g ∣ f.map (algebraMap ℤ F) := (modByMonic_eq_zero_iff_dvd hgm).1 hr0
    obtain ⟨G, hG⟩ := integralClosure.mem_lifts_of_monic_of_dvd_map F hfm hgm hdvd
    have c1 := congrArg (fun P => Polynomial.coeff P 1) hG
    have c0 := congrArg (fun P => Polynomial.coeff P 0) hG
    simp only [coeff_map, hg] at c1 c0
    simp at c1 c0
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hw⟩ := mem_OF_of_isIntegral (-(algebraMap (integralClosure ℤ F) F (G.coeff 1)))
        (IsIntegral.neg (G.coeff 1).2)
      refine ⟨w, ?_⟩; rw [hw]
      have : algebraMap (integralClosure ℤ F) F (G.coeff 1) = -trd x := c1
      rw [this, neg_neg]
    · obtain ⟨w, hw⟩ := mem_OF_of_isIntegral (algebraMap (integralClosure ℤ F) F (G.coeff 0)) (G.coeff 0).2
      refine ⟨w, ?_⟩; rw [hw]; exact c0

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

noncomputable def rO : OF := 2 * omegaO - 1
lemma coe_rO : ((rO : OF) : F) = r := by
  unfold rO; rw [show ((2 * omegaO - 1 : OF) : F) = 2 * (omegaO : F) - 1 by push_cast; rfl, coe_omegaO]
  unfold r; ext <;> simp <;> norm_num

/-- Inverse Gram matrix of the order basis, as elements of `OF`. -/
noncomputable def giO : Fin 4 → Fin 4 → OF :=
  ![![-45, 2*rO, 23, -4*rO], ![2*rO, -2, -rO, 3], ![23, -rO, -12, 2*rO], ![-4*rO, 3, 2*rO, -6]]
noncomputable def giF : Fin 4 → Fin 4 → F :=
  ![![-45, 2*r, 23, -4*r], ![2*r, -2, -r, 3], ![23, -r, -12, 2*r], ![-4*r, 3, 2*r, -6]]

@[simp] lemma coe_ofNat_OF' (n : ℕ) [n.AtLeastTwo] : ((ofNat(n) : OF) : F) = ofNat(n) :=
  map_ofNat (algebraMap OF F) n

lemma coe_giO (j k : Fin 4) : ((giO j k : OF) : F) = giF j k := by
  fin_cases j <;> fin_cases k <;> simp [giO, giF, coe_rO, coe_ofNat_OF']

lemma inv2_F : (2 : F)⁻¹ = ⟨1/2, 0⟩ := inv_eq_of_mul_eq_one_right (by ext <;> simp)
lemma inv6_F : (6 : F)⁻¹ = ⟨1/6, 0⟩ := inv_eq_of_mul_eq_one_right (by ext <;> simp <;> norm_num)
lemma half_F : (1 / 2 : F) = ⟨1/2, 0⟩ := by
  have h : (2 : F) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp at this
  rw [div_eq_iff h]; ext <;> simp
lemma sixth_F : (1 / 6 : F) = ⟨1/6, 0⟩ := by
  have h : (6 : F) ≠ 0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp at this
  rw [div_eq_iff h]; ext <;> simp <;> norm_num

lemma decompose (x : D) :
    x = ∑ j, (∑ k, giF j k * trd (orderBasis k * x)) • orderBasis j := by
  simp only [Fin.sum_univ_four, giF, orderBasis, trd]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
  · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
    ext <;> simp [r] <;> ring

lemma coe_lin_OF (m n : ℤ) : (((m : OF) + (n : OF) * omegaO : OF) : F) = (m : F) + (n : F) * omega := by
  show algebraMap OF F _ = _
  rw [map_add, map_mul, map_intCast, map_intCast, show algebraMap OF F omegaO = omega from coe_omegaO.trans omega_eq'.symm]

lemma mem_O_of_coords (x : D) (w : Fin 4 → OF) (h : x = ∑ j, ((w j : OF) : F) • orderBasis j) :
    x ∈ orderLattice := by
  rw [h]; refine Submodule.sum_mem _ fun j _ => ?_
  rw [show ((w j : OF) : F) • orderBasis j = w j • orderBasis j from algebraMap_smul F (w j) _]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma prod_mem_11 : orderBasis 1 * orderBasis 1 ∈ orderLattice :=
  mem_O_of_coords _ ![((-1:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_12 : orderBasis 1 * orderBasis 2 ∈ orderLattice :=
  mem_O_of_coords _ ![((-2:ℤ):OF) + ((4:ℤ):OF) * omegaO, ((-1:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((-2:ℤ):OF) * omegaO, ((3:ℤ):OF) + ((0:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_13 : orderBasis 1 * orderBasis 3 ∈ orderLattice :=
  mem_O_of_coords _ ![((11:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((-2:ℤ):OF) * omegaO, ((-6:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((-1:ℤ):OF) + ((2:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_21 : orderBasis 2 * orderBasis 1 ∈ orderLattice :=
  mem_O_of_coords _ ![((2:ℤ):OF) + ((-4:ℤ):OF) * omegaO, ((2:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((-1:ℤ):OF) + ((2:ℤ):OF) * omegaO, ((-3:ℤ):OF) + ((0:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_22 : orderBasis 2 * orderBasis 2 ∈ orderLattice :=
  mem_O_of_coords _ ![((-1:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_23 : orderBasis 2 * orderBasis 3 ∈ orderLattice :=
  mem_O_of_coords _ ![((1:ℤ):OF) + ((-2:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((-1:ℤ):OF) + ((0:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_31 : orderBasis 3 * orderBasis 1 ∈ orderLattice :=
  mem_O_of_coords _ ![((-12:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((6:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((-2:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_32 : orderBasis 3 * orderBasis 2 ∈ orderLattice :=
  mem_O_of_coords _ ![((-1:ℤ):OF) + ((2:ℤ):OF) * omegaO, ((-1:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((-2:ℤ):OF) * omegaO, ((2:ℤ):OF) + ((0:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma prod_mem_33 : orderBasis 3 * orderBasis 3 ∈ orderLattice :=
  mem_O_of_coords _ ![((-6:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((0:ℤ):OF) + ((0:ℤ):OF) * omegaO, ((1:ℤ):OF) + ((-2:ℤ):OF) * omegaO] (by
    simp only [Fin.sum_univ_four, orderBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.cons_val_fin_one, coe_lin_OF]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    · simp [qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar, omega_eq', QuaternionAlgebra.re_mul,
        QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      first | done | (ext <;> simp [r] <;> norm_num) | norm_num)

lemma basis_mem (i : Fin 4) : orderBasis i ∈ orderLattice := Submodule.subset_span ⟨i, rfl⟩

lemma basis0 : orderBasis 0 = 1 := rfl

lemma basis_prod_mem (i j : Fin 4) : orderBasis i * orderBasis j ∈ orderLattice := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  all_goals first
    | exact prod_mem_11 | exact prod_mem_12 | exact prod_mem_13 | exact prod_mem_21 | exact prod_mem_22
    | exact prod_mem_23 | exact prod_mem_31 | exact prod_mem_32 | exact prod_mem_33
    | (rw [basis0, one_mul]; exact basis_mem _)
    | (rw [basis0, mul_one]; exact basis_mem _)
    | (rw [basis0, mul_one]; exact basis_mem 0)

lemma smul_OF_D'' (a : OF) (x : D) : a • x = (a : F) • x := (algebraMap_smul F a x).symm

lemma O_mul_mem (x y : D) (hx : x ∈ orderLattice) (hy : y ∈ orderLattice) : x * y ∈ orderLattice := by
  have hgen : ∀ i, ∀ y ∈ orderLattice, orderBasis i * y ∈ orderLattice := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact basis_prod_mem i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [smul_OF_D'', mul_smul_comm, ← smul_OF_D'']; exact Submodule.smul_mem _ _ ha
  induction hx using Submodule.span_induction with
  | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hgen i y hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_OF_D'', smul_mul_assoc, ← smul_OF_D'']; exact Submodule.smul_mem _ _ ha

lemma O_one_mem : (1 : D) ∈ orderLattice := basis_mem 0

lemma O_ne_bot : orderLattice ≠ ⊥ := by
  intro h; have := O_one_mem; rw [h, Submodule.mem_bot] at this; exact one_ne_zero this

lemma O_trd_nrd (x : D) (hx : x ∈ orderLattice) :
    (∃ t : OF, (t : F) = trd x) ∧ (∃ n : OF, (n : F) = nrd x) :=
  trd_nrd_integral x (isIntegral_of_stable orderLattice (Submodule.fg_span (Set.finite_range _)) O_ne_bot x
    (fun y hy => O_mul_mem x y hx hy))

lemma mem_O_of_trd (x : D) (h : ∀ k, ∃ w : OF, (w : F) = trd (orderBasis k * x)) : x ∈ orderLattice := by
  choose w hw using h
  apply mem_O_of_coords x (fun j => ∑ k, giO j k * w k)
  conv_lhs => rw [decompose x]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [show ((∑ k, giO j k * w k : OF) : F) = ∑ k, ((giO j k : OF) : F) * ((w k : OF) : F) by
    push_cast; rfl]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_giO, hw]

lemma O_span_top : Submodule.span F (orderLattice : Set D) = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [decompose x]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (basis_mem j))

theorem O_isOrder : isOrder (orderLattice : Set D) :=
  ⟨⟨orderLattice, rfl, Submodule.fg_span (Set.finite_range _), O_span_top⟩, O_one_mem,
    fun x hx y hy => O_mul_mem x y hx hy⟩

theorem O_maximal : maximalOrder (orderLattice : Set D) := by
  refine ⟨O_isOrder, fun B hB hOB => ?_⟩
  obtain ⟨⟨L, hL, hfg, -⟩, hone, hmul⟩ := hB
  have hLne : L ≠ ⊥ := by
    intro h; have : (1 : D) ∈ L := by rw [← SetLike.mem_coe, hL]; exact hone
    rw [h, Submodule.mem_bot] at this; exact one_ne_zero this
  apply Set.Subset.antisymm _ hOB
  intro x hx
  apply mem_O_of_trd
  intro k
  have hbk : orderBasis k ∈ B := hOB (basis_mem k)
  have hprod : orderBasis k * x ∈ B := hmul _ hbk _ hx
  apply (trd_nrd_integral _ (isIntegral_of_stable L hfg hLne _ ?_)).1
  intro y hy
  rw [← SetLike.mem_coe, hL] at hy ⊢; exact hmul _ hprod _ hy

lemma gram_O : (fun i j => trd (orderBasis i * orderBasis j)) =
    !![2, 0, 1, -r; 0, -2, 0, -1; 1, 0, -1, -r; -r, -1, -r, 5] := by
  funext i j
  fin_cases i <;> fin_cases j <;>
  · simp [trd, orderBasis, qu, qv, half_F, sixth_F, inv2_F, inv6_F, qi, qj, qk, scalar,
      QuaternionAlgebra.re_mul]
    first | done | (ext <;> simp [r] <;> norm_num) | norm_num

lemma det_gram_O : Matrix.det (fun i j => trd (orderBasis i * orderBasis j)) = -1 := by
  rw [gram_O, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ext <;> simp [r] <;> norm_num

theorem O_unitDisc : unitDiscriminant (orderLattice : Set D) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro d ⟨b, hb, rfl⟩
    have hw : ∀ i j, ∃ w : OF, (w : F) = trd (b i * b j) := fun i j =>
      (O_trd_nrd _ (O_mul_mem _ _ (hb i) (hb j))).1
    choose w hw using hw
    have hdet : Matrix.det (fun i j => trd (b i * b j)) = algebraMap OF F (Matrix.det (Matrix.of w)) := by
      rw [RingHom.map_det]; congr 1; funext i j; rw [← hw]; rfl
    rw [hdet, SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨Matrix.det (Matrix.of w), by rw [Algebra.smul_def, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have hm : (-1 : F) ∈ Submodule.span OF {d : F | ∃ b : Fin 4 → D, (∀ i, b i ∈ (orderLattice : Set D)) ∧
        d = Matrix.det (fun i j => trd (b i * b j))} :=
      Submodule.subset_span ⟨orderBasis, fun i => basis_mem i, det_gram_O.symm⟩
    have := Submodule.smul_mem _ (-1 : OF) hm
    rw [Algebra.smul_def] at this
    simpa using this

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma Q_isPrime' : Q.IsPrime := by
  have : Q = RingHom.ker cu2 := by ext z; rw [mem_Q_iff, RingHom.mem_ker]
  rw [this]; exact RingHom.ker_isPrime cu2

lemma Q_ne_bot' : Q ≠ ⊥ := by
  intro h; have := two_mem_Q; rw [h, Ideal.mem_bot] at this
  have h2 := congrArg (fun z : OF => (z : F)) this
  simp [coe_two_OF] at h2

lemma exists_placeQ : ∃ R : Place, R.asIdeal = Q := ⟨⟨Q, Q_isPrime', Q_ne_bot'⟩, rfl⟩

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution :
  maximalOrder (orderLattice : Set D) ∧ unitDiscriminant (orderLattice : Set D) ∧
  (∀ R : Place, Nonempty (LocalD R ≃ₐ[LocalField R] Matrix (Fin 2) (Fin 2) (LocalField R))) ∧
  (alpha^2 + 3*alpha - 2 = 0 ∧ alpha ∈ Ideal.span {(2 : ℤ_[2])}) ∧
  (zeta^2 + zeta + 2 = 0 ∧ zeta ∈ Ideal.span {(2 : ℤ_[2])}) ∧
  (∃ R : Place, R.asIdeal = Q) ∧
  ∀ R : Place, R.asIdeal = Q →
    ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2],
      (∀ x, e (localize R x) = psi x) ∧
      (∀ x, localSplitting R x = e x) ∧
      e '' completed (orderLattice : Set D) R = {a | ∀ i j, ‖a i j‖ ≤ 1} ∧
      (∀ x, Matrix.det (e x) = (e (algebraMap (LocalField R) (LocalD R) (localNrd R x))) 0 0) ∧
      (∀ x, Matrix.trace (e x) = (e (algebraMap (LocalField R) (LocalD R) (localTrd R x))) 0 0) :=
  ⟨O_maximal, O_unitDisc, local_splitting, alpha_spec, zeta_spec, exists_placeQ, dyadic_splitting⟩

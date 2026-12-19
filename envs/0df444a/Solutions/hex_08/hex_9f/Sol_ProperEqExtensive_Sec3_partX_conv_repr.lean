-- Prove2me | solution 1 for ProperEqExtensive.Sec3.partX_conv_repr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:10:54.116623+00:00
-- url     : https://prove2.me/submissions/5e0660d6-def7-4347-8ab3-b1949b9c5295

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partX_conv_repr' {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) :
    v ∈ partX w ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ z : Fin d → ℝ, (∀ i, |z i| ≤ 1) ∧
      ∑ i, (w i : ℝ) * z i ≤ 1 ∧ v = t • Pi.single 0 1 + (1 - t) • Fin.cons 0 z := by
  have h0 : ∀ (t : ℝ) (z : Fin d → ℝ),
      ((t • Pi.single 0 1 + (1 - t) • Fin.cons 0 z : Fin (d + 1) → ℝ)) 0 = t := by
    intro t z; simp
  have hs : ∀ (t : ℝ) (z : Fin d → ℝ) (i : Fin d),
      ((t • Pi.single 0 1 + (1 - t) • Fin.cons 0 z : Fin (d + 1) → ℝ)) i.succ = (1 - t) * z i := by
    intro t z i; simp [Pi.single_apply, Fin.succ_ne_zero]
  constructor
  · rintro ⟨ht0, ht1, hz, hw⟩
    set t := v 0
    rcases lt_or_eq_of_le ht1 with hlt | heq
    · have hpos : 0 < 1 - t := by linarith
      refine ⟨t, ht0, ht1, fun i => v i.succ / (1 - t), fun i => ?_, ?_, ?_⟩
      · rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hz i
      · have : ∑ i, (w i : ℝ) * (v i.succ / (1 - t)) = wz w v / (1 - t) := by
          unfold wz; rw [Finset.sum_div]; congr 1; ext i; ring
        rw [this, div_le_one hpos]; exact hw
      · funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · rw [h0]
        · rw [hs]; field_simp
    · refine ⟨1, by norm_num, le_rfl, fun _ => 0, fun i => by simp, by simp, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [h0]; exact heq
      · rw [hs]
        have := hz i
        rw [heq, sub_self] at this
        simp only [sub_self, zero_mul]
        exact abs_nonpos_iff.mp this
  · rintro ⟨t, ht0, ht1, z, hz, hw, rfl⟩
    have h1t : 0 ≤ 1 - t := by linarith
    refine ⟨by rw [h0]; exact ht0, by rw [h0]; exact ht1, fun i => ?_, ?_⟩
    · rw [hs, h0, abs_mul, abs_of_nonneg h1t]
      calc (1 - t) * |z i| ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left (hz i) h1t
        _ = 1 - t := mul_one _
    · unfold wz
      simp_rw [hs]
      rw [h0]
      have : ∑ i, (w i : ℝ) * ((1 - t) * z i) = (1 - t) * ∑ i, (w i : ℝ) * z i := by
        rw [Finset.mul_sum]; congr 1; ext i; ring
      rw [this]
      calc (1 - t) * ∑ i, (w i : ℝ) * z i ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hw h1t
        _ = 1 - t := mul_one _

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) :
    v ∈ partX w ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ z : Fin d → ℝ, (∀ i, |z i| ≤ 1) ∧
      ∑ i, (w i : ℝ) * z i ≤ 1 ∧ v = t • Pi.single 0 1 + (1 - t) • Fin.cons 0 z :=
  ProperEqExtensive.Sec3.partX_conv_repr' w v

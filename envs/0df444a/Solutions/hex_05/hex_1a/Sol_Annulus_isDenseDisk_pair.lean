-- Prove2me | solution 1 for Annulus.isDenseDisk_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:48.614905+00:00
-- url     : https://prove2.me/submissions/ef216972-a7c9-4e6f-88d7-7d4f6845c4f8

module
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Definitions.hex_c7.hex_d0.Def_PlanksLean_Overlap_DenseDisk
public import Theorems.hex_56.hex_ee.Thm_Annulus_two_le_countF
public import Theorems.hex_2c.hex_f5.Thm_Annulus_measurable_countF_sub_one
public import Theorems.hex_e3.hex_59.Thm_Annulus_volume_ball_mul
public import Theorems.hex_5b.hex_7c.Thm_Annulus_Plank_mem_carrier_iff
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    {iS iR : ι} (hne : iS ≠ iR) {z : Plane} (hz : z ∈ (P iS).centerLine) {ν : Plane}
    (hν : ‖ν‖ = 1) {o : ℝ}
    (hband : ∀ x : Plane, o ≤ inner ℝ x ν → inner ℝ x ν ≤ o + w / 2 → x ∈ (P iR).carrier)
    (hzo : |inner ℝ z ν - o| ≤ w / 8) (hD : ball z (w / 2) ⊆ unitDisk) :
    IsDenseDisk P kDelta z (w / 2) := by
  refine ⟨by positivity, hD, ?_⟩
  set t := o + w / 4 - inner ℝ z ν
  set m := z + t • ν
  have ht : |t| ≤ 3 * w / 8 := by
    simp only [t]
    rw [abs_le] at hzo ⊢; constructor <;> linarith [hzo.1, hzo.2]
  have hmz : ‖m - z‖ ≤ 3 * w / 8 := by
    simp only [m, add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs]; exact ht
  have hsub : ball m (w / 8) ⊆ ball z (w / 2) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖x - z‖ = ‖(x - m) + (m - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - m‖ + ‖m - z‖ := norm_add_le _ _
      _ < w / 8 + 3 * w / 8 := by linarith
      _ = w / 2 := by ring
  have hνν : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hcount : ∀ x ∈ ball m (w / 8), 2 ≤ countF P x := by
    intro x hx
    have hxz : ‖x - z‖ < w / 2 := by rw [← dist_eq_norm]; exact hsub hx
    apply two_le_countF P hne
    · rw [(P iS).mem_carrier_iff, hw iS, ← Plank.mem_centerLine.1 hz, ← inner_sub_left]
      have := abs_real_inner_le_norm (x - z) (P iS).n
      rw [(P iS).norm_n, mul_one] at this
      linarith
    · have hxm : |inner ℝ (x - m) ν| < w / 8 := by
        have := abs_real_inner_le_norm (x - m) ν
        rw [hν, mul_one, ← dist_eq_norm] at this
        exact lt_of_le_of_lt this (mem_ball.1 hx)
      have hmν : inner ℝ m ν = o + w / 4 := by
        simp only [m, t, inner_add_left, inner_smul_left, hνν, RCLike.conj_to_real]; ring
      have hx' : inner ℝ x ν = inner ℝ (x - m) ν + (o + w / 4) := by
        rw [inner_sub_left, hmν]; ring
      rw [abs_lt] at hxm
      exact hband x (by linarith [hxm.1]) (by linarith [hxm.2])
  have h1 : volume (ball m (w / 8)) ≤ ∫⁻ x in ball z (w / 2), ((countF P x : ℝ≥0∞) - 1) := by
    calc volume (ball m (w / 8)) = ∫⁻ _ in ball m (w / 8), (1 : ℝ≥0∞) := by
          rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ x in ball m (w / 8), ((countF P x : ℝ≥0∞) - 1) := by
          refine setLIntegral_mono (measurable_countF_sub_one P) fun x hx => ?_
          refine ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top ?_
          have := hcount x hx
          have : ((2 : ℕ) : ℝ≥0∞) ≤ (countF P x : ℝ≥0∞) := by exact_mod_cast this
          simpa [one_add_one_eq_two] using this
      _ ≤ _ := lintegral_mono_set hsub
  have h2 : volume (ball m (w / 8)) = ENNReal.ofReal ((1 / 4) ^ 2) * volume (ball z (w / 2)) := by
    rw [show w / 8 = (1 / 4) * (w / 2) by ring, volume_ball_mul m (by norm_num),
      Measure.addHaar_ball_center volume m, Measure.addHaar_ball_center volume z]
  have hB0 : volume (ball z (w / 2)) ≠ 0 := (measure_ball_pos _ _ (by positivity)).ne'
  have hBt : volume (ball z (w / 2)) ≠ ∞ := measure_ball_lt_top.ne
  calc ENNReal.ofReal kDelta * volume (ball z (w / 2))
      < ENNReal.ofReal ((1 / 4) ^ 2) * volume (ball z (w / 2)) := by
        rw [ENNReal.mul_lt_mul_iff_left hB0 hBt]
        rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
        norm_num [kDelta]
    _ = volume (ball m (w / 8)) := h2.symm
    _ ≤ _ := h1
end Annulus

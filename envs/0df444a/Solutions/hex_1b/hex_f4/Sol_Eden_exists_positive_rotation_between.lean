-- Prove2me | solution 1 for Eden.exists_positive_rotation_between
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:59:32.887137+00:00
-- url     : https://prove2.me/submissions/dd3644d0-473a-4cbe-abef-1a6dfb873d20

import Definitions.hex_f4.hex_bf.Def_Eden_PeriodicSets
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Definitions.hex_88.hex_f2.Def_Eden_CircleOrbits
import Theorems.hex_43.hex_df.Thm_Eden_amplitudeSq_at_zero
import Theorems.hex_38.hex_66.Thm_Eden_amplitudeSq_zero_time
import Theorems.hex_04.hex_e7.Thm_Eden_blockRotation_apply
import Theorems.hex_ce.hex_a1.Thm_Eden_diagonalLinear_apply
import Theorems.hex_82.hex_79.Thm_Eden_evolution_origin
import Theorems.hex_91.hex_f6.Thm_Eden_evolution_zero_time
import Theorems.hex_35.hex_2d.Thm_Eden_planarAmplitude_zero_time
import Theorems.hex_43.hex_fa.Thm_Eden_planarX_origin
import Theorems.hex_30.hex_89.Thm_Eden_planarX_zero_time
import Theorems.hex_67.hex_15.Thm_Eden_planarY_origin
import Theorems.hex_b6.hex_92.Thm_Eden_planarY_zero_time
import Theorems.hex_2c.hex_0d.Thm_Eden_radialAmplitude_zero_time
import Theorems.hex_16.hex_48.Thm_Eden_radialDiscriminant_at_two
import Theorems.hex_d7.hex_12.Thm_Eden_radialDiscriminant_at_zero
import Theorems.hex_2c.hex_e1.Thm_Eden_radialDiscriminant_zero_time
import Theorems.hex_4f.hex_a4.Thm_Eden_squaredRadiusEvolution_at_one
import Theorems.hex_3f.hex_44.Thm_Eden_squaredRadiusEvolution_at_two
import Theorems.hex_0a.hex_3b.Thm_Eden_squaredRadiusEvolution_at_zero
import Theorems.hex_d0.hex_b4.Thm_Eden_squaredRadiusEvolution_zero_time
attribute [local simp] Eden.amplitudeSq_at_zero
attribute [local simp] Eden.amplitudeSq_zero_time
attribute [local simp] Eden.blockRotation_apply
attribute [local simp] Eden.diagonalLinear_apply
attribute [local simp] Eden.evolution_origin
attribute [local simp] Eden.evolution_zero_time
attribute [local simp] Eden.planarAmplitude_zero_time
attribute [local simp] Eden.planarX_origin
attribute [local simp] Eden.planarX_zero_time
attribute [local simp] Eden.planarY_origin
attribute [local simp] Eden.planarY_zero_time
attribute [local simp] Eden.radialAmplitude_zero_time
attribute [local simp] Eden.radialDiscriminant_at_two
attribute [local simp] Eden.radialDiscriminant_at_zero
attribute [local simp] Eden.radialDiscriminant_zero_time
attribute [local simp] Eden.squaredRadiusEvolution_at_one
attribute [local simp] Eden.squaredRadiusEvolution_at_two
attribute [local simp] Eden.squaredRadiusEvolution_at_zero
attribute [local simp] Eden.squaredRadiusEvolution_zero_time



set_option autoImplicit true
noncomputable section
open Set
open Eden
namespace Eden
theorem _root_.solution {x y u v s : ℝ} (hs : 0 < s)
    (hxy : x ^ 2 + y ^ 2 = s) (huv : u ^ 2 + v ^ 2 = s) :
    ∃ θ : ℝ, 0 < θ ∧ x * Real.cos θ - y * Real.sin θ = u ∧
      x * Real.sin θ + y * Real.cos θ = v := by
  let a := (x * u + y * v) / s
  let b := (x * v - y * u) / s
  have hid : (x * u + y * v) ^ 2 + (x * v - y * u) ^ 2 = s ^ 2 := by
    calc
      _ = (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by ring
      _ = _ := by rw [hxy, huv]; ring
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]
    rw [div_pow, div_pow, ← add_div, hid, div_self (pow_ne_zero 2 (ne_of_gt hs))]
  let z : ℂ := ⟨a, b⟩
  have hz : ‖z‖ = 1 := by
    have hnorm : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      change a * a + b * b = 1
      nlinarith [hab]
    nlinarith [norm_nonneg z]
  have hcos : Real.cos (Complex.arg z) = a := by
    simpa only [hz, one_mul] using Complex.norm_mul_cos_arg z
  have hsin : Real.sin (Complex.arg z) = b := by
    simpa only [hz, one_mul] using Complex.norm_mul_sin_arg z
  refine ⟨Complex.arg z + 2 * Real.pi,
    by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], ?_, ?_⟩
  · rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]
    dsimp [a, b]
    field_simp
    nlinarith [congrArg (fun w : ℝ => u * w) hxy]
  · rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]
    dsimp [a, b]
    field_simp
    nlinarith [congrArg (fun w : ℝ => v * w) hxy]
end Eden

-- Prove2me | solution 1 for CVQKD.Discrete.integrable_tiltedMass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:30.44408+00:00
-- url     : https://prove2.me/submissions/32372ad7-d0a9-4622-be8d-0dfe1c7bcb86

import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_6b.hex_4f.Thm_CVQKD_Discrete_integrable_record_mass

noncomputable section

section
/-! The continuous quadratic form and its normalization, including s = 0. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private theorem jointScore_nonneg {h a : ℝ} (ha : a ^ 2 ≤ h) (z : Outcome n × Outcome n) :
    0 ≤ jointScore h a z := by
  have hb := sq_nonneg ‖(a : ℂ) • z.1 - z.2‖
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, inner_smul_left, Complex.conj_ofReal,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hb
  change 0 ≤ a ^ 2 * ‖z.1‖ ^ 2 - 2 * ((a : ℂ) * inner ℂ z.1 z.2).re + ‖z.2‖ ^ 2 at hb
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hb
  unfold jointScore
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖z.1‖)]

private theorem tiltedMass_le {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H)
    (z : Outcome n × Outcome n) : tiltedMass s h a ψ z ≤ ‖recordVector ψ z‖ ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (jointScore_nonneg ha z)))
end CVQKD.Discrete
end

/-! The continuous quadratic form and its normalization, including s = 0. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution {s h a : ℝ} (hs : 0 ≤ s) (ha : a ^ 2 ≤ h) (ψ : Joint n H) :
    Integrable (tiltedMass s h a ψ) (volume.prod volume) := by
  have hc : Continuous (tiltedMass s h a ψ) :=
    (continuous_const.mul (continuous_jointScore h a)).rexp.mul
      ((continuous_recordVector ψ).norm.pow 2)
  apply (integrable_record_mass ψ).mono' hc.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ tiltedMass s h a ψ z by
    unfold tiltedMass; positivity)]
  exact tiltedMass_le hs ha ψ z

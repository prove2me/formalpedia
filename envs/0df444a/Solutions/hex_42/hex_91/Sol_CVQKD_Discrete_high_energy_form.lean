-- Prove2me | solution 1 for CVQKD.Discrete.high_energy_form
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:32.55036+00:00
-- url     : https://prove2.me/submissions/92fda856-3bee-4ff9-973d-532dd04e842b

import Definitions.hex_02.hex_b6.Def_CVQKD_Discrete_Protocol_Attenuation
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_c4.hex_5f.Thm_CVQKD_Discrete_OpticalTilt_rescale_integral
import Theorems.hex_6b.hex_4f.Thm_CVQKD_Discrete_integrable_record_mass
import Theorems.hex_1f.hex_11.Thm_CVQKD_Discrete_integrable_tiltedMass
import Theorems.hex_c4.hex_3d.Thm_CVQKD_Discrete_twoModeForm_zero
import Theorems.hex_5f.hex_3e.Thm_CVQKD_Energy_exponentialCoeff_real_smul

noncomputable section

section
/-! Energy tilt on an arbitrary joint vector, diagonal in the physical photon number. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ}

open CVQKD.Energy CVQKD.Invariant CVQKD.Parallel.SourceReplacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {s r : ℝ}

private theorem attenuate_high (hr : 0 ≤ r) (hr1 : r ≤ 1) (K : ℕ) (ψ : Joint n E) :
    ‖attenuate hr hr1 ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ)‖ ≤
      r^(K+1) * ‖ψ‖ := by
  rw [← show ‖((r:ℂ)^(K+1)) • ψ‖ = r^(K+1) * ‖ψ‖ by
    rw [norm_smul, norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro d
  change ‖((r:ℂ)^d.degree) • ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ) d‖ ≤
    ‖((r:ℂ)^(K+1)) • ψ d‖
  rw [evePhotonComplement_apply]
  split_ifs with h
  · simp
  simp only [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 (by omega)) (norm_nonneg _)

private theorem attenuate_record (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hrs : r^2*(1+s) = 1) (ψ : Joint n E) (x y : Outcome n) :
    recordVector (attenuate hr hr1 ψ) (x,y) =
      (Real.exp (-s * (‖r • x‖ ^ 2 + ‖r • y‖ ^ 2) / 2) : ℂ) •
        recordVector ψ (r • x,r • y) := by
  have he : recordAmplitude n (r • x) (r • y) = r • recordAmplitude n x y := by
    ext ⟨i,j⟩
    fin_cases j <;> simp [Complex.real_smul]
  have hg : Real.exp (-s * (‖r • x‖ ^ 2 + ‖r • y‖ ^ 2) / 2) *
      Real.exp (-‖r • recordAmplitude n x y‖^2 / 2) =
      Real.exp (-‖recordAmplitude n x y‖^2 / 2) := by
    rw [← Real.exp_add, norm_smul,norm_smul,norm_smul,mul_pow ‖r‖ ‖recordAmplitude n x y‖,recordAmplitude_norm_sq,
      Real.norm_eq_abs,abs_of_nonneg hr]
    congr 1
    linear_combination -(‖x‖^2 + ‖y‖^2)/2 * hrs
  apply ext_inner_left ℂ
  intro e
  simp only [recordVector, inner_smul_right,inner_eveBra,he,lp.inner_eq_tsum,← tsum_mul_left]
  apply tsum_congr
  intro d
  simp only [RCLike.inner_apply,opticalCoherent_apply,opticalCoeff,exponentialCoeff_real_smul,
    eveCoordinate_apply,Complex.real_smul]
  change inner ℂ e (((r:ℂ)^d.degree) • ψ d) * _ = _
  rw [inner_smul_right]
  simp only [map_mul,Complex.conj_ofReal,← hg]
  push_cast
  ring

private theorem energy_form (hs : 0 ≤ s) (ψ : Joint n E) :
    twoModeForm s 1 0 ψ = ((energyTilt hs).u)^ (4*n) *
      ‖attenuate (energyTilt hs).hu.le (energy_scale hs).2 ψ‖ ^ 2 := by
  let T := energyTilt hs
  have he : T.u = T.v := (energy_scale hs).1
  let χ := attenuate T.hu.le (energy_scale hs).2 ψ
  have hr : T.u^2*(1+s) = 1 := he.symm ▸ T.hq
  have hq (x y : Outcome n) : (T.u*T.v)^(2*n) * tiltedMass s 1 0 ψ (T.rescale (x,y)) =
      T.u^(4*n) * ‖recordVector χ (x,y)‖^2 := by
    unfold χ
    rw [attenuate_record _ _ hr, norm_smul, mul_pow _ _ 2, Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    simp only [OpticalTilt.rescale, tiltedMass,jointScore,← he, one_mul,mul_zero,
      zero_mul, sub_zero,← sq,← pow_mul]
    push_cast
    rw [show 2*(2*n) = 4*n by omega, show ∀ a : ℝ, 2 * (-s * a / 2) = -s * a by intro; ring]
  have h := T.rescale_integral (tiltedMass s 1 0 ψ)
  simp_rw [hq, integral_const_mul] at h
  rw [← integral_prod _ (integrable_record_mass χ),
    ← integral_prod _ (integrable_tiltedMass hs (by norm_num : (0:ℝ)^2 ≤ 1) ψ)] at h
  have hw := twoModeForm_zero 1 0 χ
  simp only [twoModeForm, tiltedMass, neg_zero, zero_mul, Real.exp_zero, one_mul] at hw
  change _ = T.u^(4*n) * ‖χ‖^2
  rw [twoModeForm,← h,mul_left_comm,hw]
end CVQKD.Discrete
end

/-! Energy tilt on an arbitrary joint vector, diagonal in the physical photon number. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ}
open CVQKD.Energy CVQKD.Invariant CVQKD.Parallel.SourceReplacement
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {s r : ℝ}

theorem solution (hs : 0 ≤ s) (K : ℕ) (ψ : Joint n E) :
    twoModeForm s 1 0 ((1 - evePhotonCutoff K : Joint n E →L[ℂ] Joint n E) ψ) ≤
      ((1+s) ^ (2*n+K+1))⁻¹ * ‖ψ‖^2 := by
  rw [energy_form hs]
  let T := energyTilt hs
  have hu := T.hu
  have hd : T.u^2 = (1+s)⁻¹ := by
    rw [(show T.u = T.v from (energy_scale hs).1)]
    exact (eq_inv_of_mul_eq_one_left T.hq)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (attenuate_high T.hu.le (energy_scale hs).2 K ψ) 2) (pow_nonneg hu.le _)).trans_eq ?_
  rw [mul_pow,← mul_assoc,← pow_mul,← pow_add,
    show 4*n+(K+1)*2 = 2*(2*n+K+1) by omega,pow_mul,hd,inv_pow]

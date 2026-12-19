-- Prove2me | solution 1 for CVQKD.Discrete.OpticalTilt.integrable_image
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:52:33.289348+00:00
-- url     : https://prove2.me/submissions/a8738457-fd5e-4ebd-af5c-847d56d46c98

import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_23.hex_54.Thm_CVQKD_Discrete_OpticalTilt_image
import Theorems.hex_c1.hex_9d.Thm_CVQKD_Discrete_OpticalTilt_multiplier_norm
import Theorems.hex_c4.hex_5f.Thm_CVQKD_Discrete_OpticalTilt_rescale_integral
import Theorems.hex_8c.hex_58.Thm_CVQKD_Discrete_OpticalTilt_retained
import Theorems.hex_05.hex_d3.Thm_CVQKD_Discrete_coherent_measurable_ae
import Theorems.hex_6b.hex_4f.Thm_CVQKD_Discrete_integrable_record_mass
import Theorems.hex_1f.hex_11.Thm_CVQKD_Discrete_integrable_tiltedMass
import Theorems.hex_07.hex_9e.Thm_CVQKD_Discrete_twoModeForm_le
import Theorems.hex_c4.hex_3d.Thm_CVQKD_Discrete_twoModeForm_zero
import Theorems.hex_bc.hex_8b.Thm_CVQKD_Fock_normalizedCoherent_norm

noncomputable section

section
/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
namespace CVQKD.Discrete

variable {n : ℕ} (T : OpticalTilt)

open CVQKD.Parallel.SourceReplacement

private theorem OpticalTilt.form_of_transport (ψ χ : PhysicalSpace n)
    (he : ∀ z : Records n, T.multiplier z • opticalRead (T.rescale z) ψ = opticalRead z χ) :
    twoModeForm T.s T.h T.a (physicalEveEquiv n ψ) = ‖χ‖ ^ 2 := by
  let v := physicalEveEquiv n ψ
  let w := physicalEveEquiv n χ
  have hi := integrable_tiltedMass T.hs T.hh v
  have ho := integrable_record_mass w
  have hq (z : Records n) : (T.u*T.v)^(2*n) * tiltedMass T.s T.h T.a v (T.rescale z) =
      ‖recordVector w z‖ ^ 2 := by
    change _ = ‖opticalRead z χ‖ ^ 2
    rw [← he z, norm_smul, mul_pow ‖T.multiplier z‖, T.multiplier_norm, mul_assoc]
    rfl
  have hr := T.rescale_integral (tiltedMass T.s T.h T.a v)
  simp_rw [hq] at hr
  rw [← integral_prod _ ho, ← integral_prod _ hi] at hr
  have hw := twoModeForm_zero T.h T.a w
  simp only [twoModeForm, tiltedMass, neg_zero, zero_mul, Real.exp_zero, one_mul] at hw
  change (Real.pi⁻¹) ^ (2*n) * (∫ z, tiltedMass T.s T.h T.a v z ∂volume.prod volume) = _
  rw [← hr, hw]
  exact congrArg (fun r : ℝ => r ^ 2) ((physicalEveEquiv n).norm_map χ)

private theorem OpticalTilt.single_norm (hn : 0 < n) {X : ParameterMatrix} (hX : X ∈ matrixBall) :
    ‖T.weight n X • normalizedCoherent n (T.F X)‖ ≤ 1 := by
  have he := T.form_of_transport (normalizedCoherent n X)
    (T.weight n X • normalizedCoherent n (T.F X)) (fun z => by
      rw [map_smul]
      exact T.retained hn z hX)
  have h := twoModeForm_le T.hs T.hh (physicalEveEquiv n (normalizedCoherent n X))
  rw [he, (physicalEveEquiv n).norm_map, normalizedCoherent_norm n hn X hX] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp h

variable {μ : Measure ParameterMatrix}
end CVQKD.Discrete
end

/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Parallel.SourceReplacement
variable {μ : Measure ParameterMatrix}
open CVQKD.Discrete.OpticalTilt

theorem solution (hn : 0 < n) (hb : ∀ᵐ X ∂μ, X ∈ matrixBall)
    {b : ParameterMatrix → ℂ} (hi : Integrable b μ) :
    Integrable (fun X => (b X * T.weight n X) • normalizedCoherent n (T.F X)) μ := by
  have hw : Measurable (T.weight n) :=
    (Complex.continuous_ofReal.measurable.comp (T.D_measurable.sqrt.inv.pow_const n))
  apply hi.norm.mono' ((hi.aestronglyMeasurable.mul hw.aestronglyMeasurable).smul
    (coherent_measurable_ae hn T.F T.continuous.measurable (hb.mono (fun _ hx => T.image hx))))
  filter_upwards [hb] with X hX
  change ‖(b X * T.weight n X) • normalizedCoherent n (T.F X)‖ ≤ ‖b X‖
  rw [mul_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (T.single_norm hn hX)

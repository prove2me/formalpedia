-- Prove2me | solution 1 for CVQKD.Amplitude.rankOne_field_distance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:50.91019+00:00
-- url     : https://prove2.me/submissions/26fe52bb-b2ec-4378-af86-73e8fdcb7de9

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Theorems.hex_3b.hex_30.Thm_CVQKD_Continuous_integrated_sqrt_mul_le
import Theorems.hex_a6.hex_28.Thm_CVQKD_Parallel_ClippingAssembly_rankOne_sub_norm_le_product

noncomputable section

section
/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}

/-- Exact scalar integral interpretation of the existing Hilbert L² norm. -/
private theorem toL2_norm_sq {f : X → H} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f))]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

variable [CompleteSpace H]
end CVQKD.Amplitude
end

/-! Hilbert-vector fields, global radial correction and the unhalved
rank-one distance. No completeness of a trace-class subtype is used. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC CVQKD.Parallel.ClippingAssembly
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace X] {μ : Measure X}
variable [CompleteSpace H]

theorem solution {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    {ε : ℝ} (hvm : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ 1)
    (hwm : (∫ x, ‖w x‖ ^ 2 ∂μ) ≤ 1)
    (he : (∫ x, ‖v x - w x‖ ^ 2 ∂μ) ≤ ε) :
    Integrable (fun x => ‖rankOneHermitian (v x) - rankOneHermitian (w x)‖) μ ∧
      (∫ x, ‖rankOneHermitian (v x) - rankOneHermitian (w x)‖ ∂μ) ≤ 2 * Real.sqrt ε := by
  have hid := ((integrable_rankOne_field hv).sub (integrable_rankOne_field hw)).norm
  have hav : ‖hv.toLp v‖ ≤ 1 := by rw [← toL2_norm_sq hv] at hvm; nlinarith [norm_nonneg (hv.toLp v)]
  have haw : ‖hw.toLp w‖ ≤ 1 := by rw [← toL2_norm_sq hw] at hwm; nlinarith [norm_nonneg (hw.toLp w)]
  have hsum : (∫ x, ‖v x + w x‖ ^ 2 ∂μ) ≤ 4 := by
    change (∫ x, ‖(v + w) x‖ ^ 2 ∂μ) ≤ 4
    rw [← toL2_norm_sq (hv.add hw), MemLp.toLp_add hv hw]
    have hn := norm_add_le (hv.toLp v) (hw.toLp w)
    nlinarith [norm_nonneg (hv.toLp v + hw.toLp w)]
  have hm := (memLp_two_iff_integrable_sq_norm (hv.add hw).1).mp (hv.add hw)
  have hdiff := (memLp_two_iff_integrable_sq_norm (hv.sub hw).1).mp (hv.sub hw)
  obtain ⟨hgi, hgb⟩ := CVQKD.Continuous.integrated_sqrt_mul_le hm hdiff
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ => sq_nonneg _))
  refine ⟨hid, ?_⟩
  calc
    _ ≤ ∫ x, Real.sqrt (‖v x + w x‖ ^ 2 * ‖v x - w x‖ ^ 2) ∂μ := by
      apply integral_mono hid hgi
      intro x
      change ‖rankOneHermitian (v x) - rankOneHermitian (w x)‖ ≤
        Real.sqrt (‖v x + w x‖ ^ 2 * ‖v x - w x‖ ^ 2)
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm]
      exact rankOne_sub_norm_le_product _ _
    _ ≤ Real.sqrt (∫ x, ‖v x + w x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x - w x‖ ^ 2 ∂μ) := hgb
    _ ≤ 2 * Real.sqrt ε := by
      apply mul_le_mul _ (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (by norm_num)
      exact (Real.sqrt_le_sqrt hsum).trans_eq (by norm_num)

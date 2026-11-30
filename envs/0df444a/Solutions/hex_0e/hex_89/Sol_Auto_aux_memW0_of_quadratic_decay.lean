-- Prove2me | solution 1 for Auto.aux_memW0_of_quadratic_decay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:05.376703+00:00
-- url     : https://prove2.me/submissions/a32e302a-00ab-449c-94e5-da92914074d8

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_80.hex_87.Thm_Auto_continuous_wienerEnvelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {f : ℝ → ℂ} (c : ℝ) (hc : 0 ≤ c)
    (hcont : Continuous f)
    (hdecay : ∀ x : ℝ, ‖f x‖ ≤ c * (1 + x ^ 2)⁻¹) : MemW0 f := by
  have hlocal (x : ℝ) :
      wienerEnvelope f 1 x ≤ 4 * c * (1 + x ^ 2)⁻¹ := by
    have hdenx : 0 < 1 + x ^ 2 := by positivity
    unfold wienerEnvelope
    apply csSup_le
    · exact (Metric.nonempty_closedBall.mpr zero_le_one).image _
    rintro _ ⟨z, hz, rfl⟩
    have hzabs : |z| ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] using hz
    have hshift_sq : 1 + x ^ 2 ≤ 4 * (1 + (x + z) ^ 2) := by
      have hzsq : z ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          (sq_le_sq₀ (abs_nonneg z) zero_le_one).mpr hzabs
      have hxsq : x ^ 2 ≤ 2 * (x + z) ^ 2 + 2 * z ^ 2 := by
        nlinarith [sq_nonneg (x + 2 * z)]
      nlinarith
    have hdeny : 0 < 1 + (x + z) ^ 2 := by positivity
    have hinv : (1 + (x + z) ^ 2)⁻¹ ≤ 4 * (1 + x ^ 2)⁻¹ := by
      rw [show (1 + (x + z) ^ 2)⁻¹ = 1 / (1 + (x + z) ^ 2) by field_simp,
        show 4 * (1 + x ^ 2)⁻¹ = 4 / (1 + x ^ 2) by field_simp]
      exact (div_le_div_iff₀ hdeny hdenx).2 (by simpa using hshift_sq)
    calc
      ‖f (x + z)‖ ≤ c * (1 + (x + z) ^ 2)⁻¹ := hdecay _
      _ ≤ c * (4 * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hc
      _ = 4 * c * (1 + x ^ 2)⁻¹ := by ring
  refine ⟨hcont, ?_⟩
  have hmajorant : Integrable (fun x : ℝ => 4 * c * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (4 * c)
  refine hmajorant.mono_nonneg
    (continuous_wienerEnvelope hcont 1).aestronglyMeasurable
    (ae_of_all _ fun x => aux_wienerEnvelope_nonneg hcont zero_le_one x)
    (ae_of_all _ fun x => hlocal x)
end Auto

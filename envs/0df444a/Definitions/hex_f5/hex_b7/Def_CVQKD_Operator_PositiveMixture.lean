-- Prove2me | Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
-- name    : CVQKD_Operator_PositiveMixture
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:38.808533+00:00
-- url     : https://prove2.me/theorems/f5b76256-b02b-5f8b-8264-9d674c783685
-- title:
--   CVQKD definitions for Operator / PositiveMixture
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Operator.PositiveMixture` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `aestronglyMeasurable_rankOne`, `complex_diagonal_rankOne_integral`, `continuous_rankOne_self`, `hilbertBasis_tsum_norm_sq`, `inner_rankOne_integral`, `integrable_rankOne_matrixElement`, `integrable_rankOne_of_norm_one`, `isPositive_rankOne_integral` (8 declarations in total).
--
--   Mathematically, these definitions belong to the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Operator.PositiveMixture` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/PositiveMixture.lean#L12-L119

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Mathlib.MeasureTheory.Function.L2Space

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
namespace CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
@[fun_prop] theorem continuous_rankOne_self :
    Continuous (fun x : H => InnerProductSpace.rankOne ℂ x x) := by
  simp_rw [InnerProductSpace.rankOne_def]
  exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
    (innerSL ℂ).continuous).clm_apply continuous_id

omit [CompleteSpace H] in
theorem aestronglyMeasurable_rankOne {ψ : X → H} (hψ : AEStronglyMeasurable ψ μ) :
    AEStronglyMeasurable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ :=
  continuous_rankOne_self.comp_aestronglyMeasurable hψ

omit [CompleteSpace H] in
theorem integrable_rankOne_of_norm_one [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ := by
  apply (integrable_const (1 : ℝ)).mono' (aestronglyMeasurable_rankOne hψ)
  filter_upwards [hnorm] with x hx
  simp [hx]

omit [CompleteSpace H] in
theorem integrable_rankOne_matrixElement {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u v : H) :
    Integrable (fun x => inner ℂ u (ψ x) * inner ℂ (ψ x) v) μ := by
  have h := ((ContinuousLinearMap.apply ℂ H v).integrable_comp hi).const_inner (𝕜 := ℂ) u
  convert h using 1
  funext x
  simp [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]

theorem inner_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u v : H) :
    inner ℂ u ((∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) v) =
      ∫ x, inner ℂ u (ψ x) * inner ℂ (ψ x) v ∂μ := by
  rw [ContinuousLinearMap.integral_apply hi,
    ← integral_inner (𝕜 := ℂ) (show Integrable (fun x => (InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) v) μ from (ContinuousLinearMap.apply ℂ H v).integrable_comp hi)]
  simp [InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]

theorem complex_diagonal_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    inner ℂ u ((∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) u) =
      ((∫ x, ‖inner ℂ u (ψ x)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [inner_rankOne_integral hi, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  rw [← inner_conj_symm (ψ x) u, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem isPositive_rankOne_integral {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) :
    (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  rw [← inner_conj_symm _ u, complex_diagonal_rankOne_integral hi u]
  simp only [Complex.conj_ofReal]
  exact ⟨rfl, integral_nonneg (fun _ => sq_nonneg _)⟩

omit [CompleteSpace H] in
theorem hilbertBasis_tsum_norm_sq {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    (∑' i, ENNReal.ofReal (‖inner ℂ (b i) x‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hs := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have hterm (i : ι) : (inner ℂ x (b i) * inner ℂ (b i) x).re = ‖inner ℂ (b i) x‖ ^ 2 := by
    rw [← inner_conj_symm x (b i), RCLike.conj_mul]
    norm_cast
  simp_rw [hterm] at hs
  have he : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [he] at hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

end CVQKD.Operator



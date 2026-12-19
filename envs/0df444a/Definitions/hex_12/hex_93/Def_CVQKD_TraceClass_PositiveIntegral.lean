-- Prove2me | Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
-- name    : CVQKD_TraceClass_PositiveIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:13.837798+00:00
-- url     : https://prove2.me/theorems/1293961f-c24b-51ad-861f-f85e4e2b82d3
-- title:
--   CVQKD definitions for TraceClass / PositiveIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PositiveIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. A narrow, genuine integration interface for positive trace-norm integrable density fields. Integrals are taken in the complete ambient bounded-operator space. Positivity and Tonelli's theorem identify their trace and prove that they belong to the actual trace class. No completeness of the trace-class subtype in either norm is assumed. Specifically, it provides `ambientIntegral`, `ambientIntegral_diagonal`, `ambientIntegral_inner`, `ambientIntegral_mem`, `ambientIntegral_positive`, `ambient_integrable`, `densityIntegral`, `densityIntegral_congr_ae`, `densityIntegral_norm`, `densityIntegral_operator`, and 6 further auxiliary declarations (16 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PositiveIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/PositiveIntegral.lean#L21-L149

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! A narrow, genuine integration interface for positive trace-norm
integrable density fields. Integrals are taken in the complete ambient
bounded-operator space. Positivity and Tonelli's theorem identify their
trace and prove that they belong to the actual trace class. No completeness
of the trace-class subtype in either norm is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem integrable_of_positive_trace {f : X → HermitianTC H}
    (hm : AEStronglyMeasurable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x))
    (ht : Integrable (fun x => realTrace (f x)) μ) : Integrable f μ := by
  apply ht.mono' hm
  filter_upwards [hp] with x hx
  change traceNorm (f x) ≤ realTrace (f x)
  exact hx.traceNorm_eq.le

theorem ambient_integrable {f : X → HermitianTC H} (hf : Integrable f μ) :
    Integrable (fun x => operator (f x)) μ := operatorCLM.integrable_comp hf

def ambientIntegral (f : X → HermitianTC H) (μ : Measure X) : H →L[ℂ] H :=
  ∫ x, operator (f x) ∂μ

theorem ambientIntegral_positive {f : X → HermitianTC H} (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    (ambientIntegral f μ).IsPositive := by
  rw [← nonneg_iff_isPositive]
  exact integral_nonneg_of_ae (hp.mono fun _ h => (nonneg_iff_isPositive _).mpr h)

theorem ambientIntegral_inner {f : X → HermitianTC H} (hf : Integrable f μ) (u v : H) :
    inner ℂ u (ambientIntegral f μ v) = ∫ x, inner ℂ u (operator (f x) v) ∂μ := by
  rw [ambientIntegral, ContinuousLinearMap.integral_apply (ambient_integrable hf)]
  exact (integral_inner (𝕜 := ℂ)
    ((ContinuousLinearMap.apply ℂ H v).integrable_comp (ambient_integrable hf)) u).symm

theorem integrable_diagonal {f : X → HermitianTC H} (hf : Integrable f μ) (u : H) :
    Integrable (fun x => (inner ℂ u (operator (f x) u)).re) μ :=
  (((ContinuousLinearMap.apply ℂ H u).integrable_comp (ambient_integrable hf)).const_inner (𝕜 := ℂ) u).re

theorem ambientIntegral_diagonal {f : X → HermitianTC H} (hf : Integrable f μ) (u : H) :
    (inner ℂ u (ambientIntegral f μ u)).re = ∫ x, (inner ℂ u (operator (f x) u)).re ∂μ := by
  rw [ambientIntegral_inner hf]
  exact (integral_re
    (((ContinuousLinearMap.apply ℂ H u).integrable_comp (ambient_integrable hf)).const_inner (𝕜 := ℂ) u)).symm

theorem positiveTrace_ambientIntegral_eq [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    positiveOperatorTrace (ambientIntegral f μ) = ENNReal.ofReal (∫ x, realTrace (f x) ∂μ) := by
  let b := chosenBasis H
  let : Countable (basisIndex H) := hilbertBasis_countable b
  rw [positiveOperatorTrace_eq_basis b (ambientIntegral_positive hp)]
  simp_rw [ambientIntegral_diagonal hf]
  calc
    _ = ∑' i, ∫⁻ x, ENNReal.ofReal (inner ℂ (b i) (operator (f x) (b i))).re ∂μ := by
      apply tsum_congr
      intro i
      exact ofReal_integral_eq_lintegral_ofReal (integrable_diagonal hf (b i))
        (hp.mono fun _ h => positive_diagonal_nonneg h _)
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (inner ℂ (b i) (operator (f x) (b i))).re ∂μ := by
      exact (lintegral_tsum (fun i =>
        (integrable_diagonal hf (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)).symm
    _ = ∫⁻ x, ENNReal.ofReal (realTrace (f x)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hp] with x hx
      rw [← positiveOperatorTrace_eq_basis b hx, positive_trace _ hx,
        ENNReal.ofReal_toReal ((positive_mem_iff hx).mp (operator_mem (f x)))]
    _ = _ := (ofReal_integral_eq_lintegral_ofReal (traceCLM.integrable_comp hf)
      (hp.mono fun _ h => h.trace_nonneg)).symm

theorem ambientIntegral_mem [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    ambientIntegral f μ ∈ hermitianOperators H := by
  have hpos := ambientIntegral_positive hp
  apply mem_iff_selfAdjoint.mpr
  refine ⟨(positive_mem_iff hpos).mpr ?_, hpos.isSymmetric.clm_adjoint_eq⟩
  rw [positiveTrace_ambientIntegral_eq hf hp]
  exact ENNReal.ofReal_ne_top

/-- A total representative for the positive density integral. All uses in
the reduction prove `Integrable f` and almost-everywhere positivity first;
the following theorem then identifies it with the genuine ambient integral.
The fallback is used only for unspecified exceptional fibers. -/
def densityIntegral (f : X → HermitianTC H) (μ : Measure X) : HermitianTC H :=
  if h : ambientIntegral f μ ∈ hermitianOperators H then ⟨ambientIntegral f μ, h⟩ else 0

theorem densityIntegral_operator [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    operator (densityIntegral f μ) = ambientIntegral f μ := by
  rw [densityIntegral, dif_pos (ambientIntegral_mem hf hp)]
  rfl

theorem densityIntegral_positive [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) : Positive (densityIntegral f μ) := by
  unfold Positive
  rw [densityIntegral_operator hf hp]
  exact ambientIntegral_positive hp

theorem densityIntegral_trace [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    realTrace (densityIntegral f μ) = ∫ x, realTrace (f x) ∂μ := by
  rw [positive_trace _ (densityIntegral_positive hf hp), densityIntegral_operator hf hp,
    positiveTrace_ambientIntegral_eq hf hp,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (hp.mono fun _ h => h.trace_nonneg))]

theorem densityIntegral_norm [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    ‖densityIntegral f μ‖ = ∫ x, ‖f x‖ ∂μ := by
  change traceNorm (densityIntegral f μ) = _
  rw [(densityIntegral_positive hf hp).traceNorm_eq, densityIntegral_trace hf hp]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  exact hx.traceNorm_eq.symm

theorem densityIntegral_smul [SeparableSpace H] {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) {c : ℝ} (hc : 0 ≤ c) :
    densityIntegral (fun x => c • f x) μ = c • densityIntegral f μ := by
  apply operator_injective
  rw [densityIntegral_operator (f := fun x => c • f x) (hf.smul c) (hp.mono fun _ h => h.smul hc),
    map_smul, densityIntegral_operator hf hp]
  simp only [ambientIntegral, map_smul]
  exact integral_smul c _

omit [CompleteSpace H] in
theorem densityIntegral_congr_ae {f g : X → HermitianTC H}
    (hfg : f =ᵐ[μ] g) : densityIntegral f μ = densityIntegral g μ := by
  have h : ambientIntegral f μ = ambientIntegral g μ :=
    integral_congr_ae (hfg.mono fun _ h => congrArg operator h)
  simp only [densityIntegral, h]

end CVQKD.TraceClass.HermitianTC



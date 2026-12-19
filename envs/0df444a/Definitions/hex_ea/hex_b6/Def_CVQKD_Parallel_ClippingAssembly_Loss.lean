-- Prove2me | Definitions.hex_ea.hex_b6.Def_CVQKD_Parallel_ClippingAssembly_Loss
-- name    : CVQKD_Parallel_ClippingAssembly_Loss
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:42.074554+00:00
-- url     : https://prove2.me/theorems/eab68744-64a6-5d03-89e2-8d96b844f2f0
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / Loss
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.Loss` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Positive square-root loss and integral transport. All trace-class integrals use the existing positive density integral in complete ambient operators; completeness of the trace-class subtype is never assumed. Specifically, it provides `defectRoot`, `defectRoot_energy`, `filterLoss`, `filterLoss_densityIntegral`, `filterLoss_eq_positive_pair`, `filterLoss_integrable`, `filterLoss_mono`, `filterLoss_smul`, `norm_sq_apply_selfAdjoint`, `positiveContraction_norm_le`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.Loss` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/Loss.lean#L17-L147

import Definitions.hex_b6.hex_b3.Def_CVQKD_Parallel_ClippingAssembly_Gentle
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_57.hex_c3.Def_CVQKD_TraceClass_TraceNormSandwich
import Definitions.hex_db.hex_fb.Def_CVQKD_VirtualSymmetry_CompressionIntegral
import Theorems.hex_d6.hex_29.Thm_CVQKD_TraceClass_HermitianTC_continuous_sandwichMap_joint
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub
import Theorems.hex_1c.hex_d4.Thm_CVQKD_TraceClass_HermitianTC_sandwich_densityIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Positive square-root loss and integral transport. All trace-class
integrals use the existing positive density integral in complete ambient
operators; completeness of the trace-class subtype is never assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lost trace under a bounded filter, before acceptance. -/
def filterLoss (A : H →L[ℂ] H) (T : HermitianTC H) : ℝ :=
  realTrace T - realTrace (sandwichMap A T)

/-- The positive square root used to pair a contraction defect with a state. -/
def defectRoot (A : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (1 - A ^ 2)

theorem trace_mono {T S : HermitianTC H} (h : operator T ≤ operator S) :
    realTrace T ≤ realTrace S := by
  have hp := ((operator_le_iff_positive_sub T S).mp h).trace_nonneg
  simpa only [map_sub, sub_nonneg] using hp

theorem sandwich_mono (A : H →L[ℂ] H) {T S : HermitianTC H}
    (h : operator T ≤ operator S) :
    operator (sandwichMap A T) ≤ operator (sandwichMap A S) :=
  positiveMap_operator_mono (sandwichMap A) (fun _ hp => sandwichMap_positive A hp) h

theorem positiveContraction_norm_le (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) : ‖A‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg A h0).mpr h1

theorem positiveContraction_sq_le_one (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) : A ^ 2 ≤ 1 := by
  simpa using CStarAlgebra.pow_antitone h0 h1 (show 0 ≤ 2 by decide)

theorem norm_sq_apply_selfAdjoint (A : H →L[ℂ] H)
    (hA : A.adjoint = A) (v : H) :
    ‖A v‖ ^ 2 = (inner ℂ v ((A ^ 2) v)).re := by
  change _ = (inner ℂ v (A (A v))).re
  calc
    _ = (inner ℂ v (A.adjoint (A v))).re := by
      rw [adjoint_inner_right]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (A v)
    _ = _ := by rw [hA]

set_option maxHeartbeats 800000 in
theorem defectRoot_energy (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) (v : H) :
    ‖defectRoot A v‖ ^ 2 = ‖v‖ ^ 2 - ‖A v‖ ^ 2 := by
  have hA := (nonneg_iff_isPositive A).mp h0
  have hR : 0 ≤ 1 - A ^ 2 := sub_nonneg.mpr (positiveContraction_sq_le_one A h0 h1)
  have hK : (defectRoot A).adjoint = defectRoot A :=
    ((nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg _)).isSymmetric.clm_adjoint_eq
  have hK2 : (defectRoot A) ^ 2 = 1 - A ^ 2 := by
    exact (pow_two _).trans (CFC.sqrt_mul_sqrt_self _ hR)
  rw [norm_sq_apply_selfAdjoint _ hK, hK2]
  simp only [sub_apply, inner_sub_right, Complex.sub_re]
  change (inner ℂ v v).re - (inner ℂ v ((A ^ 2) v)).re = _
  have hv : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [hv, ← norm_sq_apply_selfAdjoint A hA.isSymmetric.clm_adjoint_eq]

/-- Lost trace is exactly a positive square-root sandwich. This identity
uses fixed Hilbert-basis columns, not any spectral-loss sum. -/
theorem filterLoss_eq_positive_pair (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) {T : HermitianTC H} (hT : Positive T) :
    filterLoss A T = realTrace (sandwichMap (defectRoot A) T) := by
  let b := chosenBasis H
  have h := (positive_hasSum_sqrt_columns b hT).sub (positive_hasSum_sandwich_trace b hT A)
  have hk := positive_hasSum_sandwich_trace b hT (defectRoot A)
  exact h.unique (hk.congr_fun fun i => (defectRoot_energy A h0 h1 _).symm)

/-- Order comparison for loss uses the positive square-root sandwich.
There is no commutation hypothesis between `A` and either state. -/
theorem filterLoss_mono (A : H →L[ℂ] H)
    (h0 : 0 ≤ A) (h1 : A ≤ 1) {T S : HermitianTC H}
    (hT : Positive T) (hS : Positive S) (hTS : operator T ≤ operator S) :
    filterLoss A T ≤ filterLoss A S := by
  rw [filterLoss_eq_positive_pair A h0 h1 hT, filterLoss_eq_positive_pair A h0 h1 hS]
  exact trace_mono (sandwich_mono (defectRoot A) hTS)

@[simp] theorem filterLoss_smul (A : H →L[ℂ] H) (c : ℝ) (T : HermitianTC H) :
    filterLoss A (c • T) = c * filterLoss A T := by
  simp only [filterLoss, map_smul, smul_eq_mul, mul_sub]

section Integral
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Variable bounded sandwiches are strongly measurable in trace norm. -/
theorem sandwichField_measurable {A : X → H →L[ℂ] H} {f : X → HermitianTC H}
    (hA : AEStronglyMeasurable A μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => sandwichMap (A x) (f x)) μ :=
  continuous_sandwichMap_joint.comp_aestronglyMeasurable (hA.prodMk hf)

/-- Contraction domination proves integrability, including infinite record
measure spaces. No integrable reciprocal threshold is required. -/
theorem sandwichField_integrable {A : X → H →L[ℂ] H} {f : X → HermitianTC H}
    (hA : AEStronglyMeasurable A μ) (hf : Integrable f μ)
    (hAn : ∀ᵐ x ∂μ, ‖A x‖ ≤ 1) :
    Integrable (fun x => sandwichMap (A x) (f x)) μ := by
  apply hf.norm.mono' (sandwichField_measurable hA hf.aestronglyMeasurable)
  exact hAn.mono fun x hx => sandwichMap_contraction (A x) hx (f x)

theorem filterLoss_integrable {A : X → H →L[ℂ] H} {f : X → HermitianTC H}
    (hf : Integrable f μ) (hAf : Integrable (fun x => sandwichMap (A x) (f x)) μ) :
    Integrable (fun x => filterLoss (A x) (f x)) μ :=
  (traceCLM.integrable_comp hf).sub (traceCLM.integrable_comp hAf)

/-- Fixed-filter loss commutes with positive density integration. -/
theorem filterLoss_densityIntegral [SeparableSpace H]
    (A : H →L[ℂ] H) {f : X → HermitianTC H}
    (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) :
    filterLoss A (densityIntegral f μ) = ∫ x, filterLoss A (f x) ∂μ := by
  have hi : Integrable (fun x => sandwichMap A (f x)) μ := (sandwichCLM A).integrable_comp hf
  rw [filterLoss, densityIntegral_trace hf hp, sandwich_densityIntegral A hf hp,
    densityIntegral_trace hi (hp.mono fun _ hx => sandwichMap_positive A hx)]
  exact (integral_sub (traceCLM.integrable_comp hf)
    (traceCLM.integrable_comp ((sandwichCLM A).integrable_comp hf))).symm

end Integral
end CVQKD.Parallel.ClippingAssembly



-- Prove2me | solution 1 for CVQKD.Batched.fullRecord_joint_key_abort
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:53.126458+00:00
-- url     : https://prove2.me/submissions/2f05f67c-4661-4e95-b9ab-e18ff264f066

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_b8.hex_88.Thm_CVQKD_Batched_fullRecord_joint_key_abort_bound
import Theorems.hex_3f.hex_61.Thm_CVQKD_Parallel_Extraction_manuscript_key_length_pa_bound

noncomputable section

/-! The contributed classical extraction theorem applied to the existing
batched protocol. The same full-record witness supplies both approximation
and domination. Verification, good-map contraction and the m+r leakage
allowance are derived here; no second protocol or output state is introduced.
The complete actual abort output and actual retained marginal are preserved. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction CVQKD.SecondSimplification CVQKD.Security CVQKD.Integration
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem solution
    {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hrm : (∫ xy, realTrace (real xy) ∂recordMeasure n) ≤ 1)
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (b d : ℝ)
    (herr : (∫ xy, ‖P.test.event.indicator real xy - witness xy‖
      ∂recordMeasure n) ≤ d)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        (2 : ℝ) ^ b • operator (gaussianEveReference n s σ μ y))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) (epsPA : ℝ) (hε : 0 < epsPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b - (m : ℝ) - (r : ℝ) -
      2 * Real.logb 2 (1 / epsPA)) :
    (1 / 2 : ℝ) * ‖actualFlaggedKeyState P p hash real -
      idealFlaggedKeyState P p hash real‖ ≤ d + (2 : ℝ) ^ (-(r : ℤ)) + epsPA / 2 := by
  have h := fullRecord_joint_key_abort_bound P hs hs0 hσ hσ0 hσ1 real witness
    hr hw hrp hwp hrm hwm ((2 : ℝ) ^ b) d (by positivity)
    herr hdom p hp hash hh ell hcard
  have hlen' : (ell : ℝ) ≤ 2 * (n : ℝ) - b - Real.logb 2 1 -
      (m : ℝ) - (r : ℝ) - 2 * Real.logb 2 (1 / epsPA) := by
    simpa only [Real.logb_one, sub_zero] using hlen
  have hpa := manuscript_key_length_pa_bound ell n m r 1 b epsPA (by norm_num) hε hlen'
  simp only [one_mul] at hpa
  unfold KernelProtocol.prehashCoefficient at h
  linarith

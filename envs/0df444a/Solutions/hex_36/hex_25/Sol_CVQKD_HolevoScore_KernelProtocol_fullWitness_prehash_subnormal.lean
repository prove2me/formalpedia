-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.fullWitness_prehash_subnormal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:00.242287+00:00
-- url     : https://prove2.me/submissions/89328a60-eec0-4545-bd82-3dc9f816b2c7

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a1.hex_04.Thm_CVQKD_HolevoScore_KernelProtocol_goodKernel_eq_leakedOutput
import Theorems.hex_ab.hex_6e.Thm_CVQKD_HolevoScore_KernelProtocol_goodKernel_error_le
import Theorems.hex_d2.hex_3a.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_trace_le
import Theorems.hex_a6.hex_c9.Thm_CVQKD_Parallel_Reconciliation_leakedOutput_domination
import Theorems.hex_59.hex_3f.Thm_CVQKD_Parallel_Reconciliation_softDensity_integrable
import Theorems.hex_a2.hex_e0.Thm_CVQKD_Parallel_Reconciliation_softDensity_positive
import Theorems.hex_f4.hex_de.Thm_CVQKD_SecondSimplification_announcementEve_positive_subnormal
import Theorems.hex_6e.hex_17.Thm_CVQKD_SecondSimplification_announcementEve_trace_le_one
import Theorems.hex_60.hex_02.Thm_CVQKD_SecondSimplification_leakedReference_trace_mass
import Theorems.hex_f0.hex_88.Thm_CVQKD_SecondSimplification_softDensity_domination_subnormal

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.SecondSimplification ContinuousLinearMap
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

omit [MeasurableSpace F] [MeasurableSingletonClass F] in
private theorem prehashReference_positive_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (Q : P.PublicTranscript) :
    Positive (P.prehashReference s σ μ Q) := by
  apply leakedReference_positive _ _ P.seed_nonneg
  intro c
  exact announcementEve_positive_subnormal n (measurable_canonicalAnnounce n P.divisible q)
    hs hs0 hσ hσ0 hσ1 c

omit [MeasurableSpace F] [MeasurableSingletonClass F] in
private theorem prehashReference_trace_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    (∑ Q, realTrace (P.prehashReference s σ μ Q)) ≤ 1 := by
  have h := leakedReference_trace_mass (M := P.LeakedMessage) P.seedProbability
    (softReference n P.divisible q s σ μ) P.seed_sum
  have ht := announcementEve_trace_le_one n (measurable_canonicalAnnounce n P.divisible q)
    hs hs0 hσ hσ0 hσ1
  simpa only [prehashReference, PublicTranscript, LeakedMessage, Fintype.sum_prod_type] using h.trans_le ht

private theorem goodKernel_domination_subnormal {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (A : ℝ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => w (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (z : RawTargets n) (Q : P.PublicTranscript) :
    operator (P.goodKernel.mapDensity w (recordMeasure n) (z,Q)) ≤
      P.prehashCoefficient A • operator (P.prehashReference s σ μ Q) := by
  rcases Q with ⟨c,f,msg⟩
  rw [P.goodKernel_eq_leakedOutput hwi hwp z c f msg]
  have h := leakedOutput_domination P.seedProbability P.seed_nonneg P.goodSelection
    (fun z c f msg => (P.goodSelection_measurable z c f msg).aestronglyMeasurable)
    (fun z c f msg => Eventually.of_forall (P.goodSelection_nonneg z c f msg))
    (fun z c f msg => Eventually.of_forall (P.goodSelection_le_one z c f msg))
    (softDensity n P.divisible q w)
    (softDensity_integrable n P.divisible q hwi)
    (softDensity_positive n P.divisible q hwp)
    (softReference n P.divisible q s σ μ) (A / (2 : ℝ) ^ (2*n))
    (softDensity_domination_subnormal n P.divisible q hs hs0 hσ hσ0 hσ1 hwi hwp A hdom) z c f msg
  convert h using 1
  congr 1
  rw [P.leakedMessage_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, prehashCoefficient]
  ring
end CVQKD.HolevoScore.KernelProtocol
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.SecondSimplification ContinuousLinearMap
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (A δ : ℝ) (herr : (∫ xy, ‖real xy - witness xy‖ ∂recordMeasure n) ≤ δ)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y)) :
    (∀ Q, Positive (P.prehashReference s σ μ Q)) ∧
    (∑ Q, realTrace (P.prehashReference s σ μ Q)) ≤ 1 ∧
    (∀ i, Positive (P.goodKernel.mapDensity witness (recordMeasure n) i)) ∧
    (∑ i, realTrace (P.goodKernel.mapDensity witness (recordMeasure n) i)) ≤ 1 ∧
    (∀ z Q, operator (P.goodKernel.mapDensity witness (recordMeasure n) (z,Q)) ≤
      P.prehashCoefficient A • operator (P.prehashReference s σ μ Q)) ∧
    (∑ i, ‖P.goodKernel.mapDensity real (recordMeasure n) i -
      P.goodKernel.mapDensity witness (recordMeasure n) i‖) ≤ δ := by
  exact ⟨P.prehashReference_positive_subnormal hs hs0 hσ hσ0 hσ1,
    P.prehashReference_trace_subnormal hs hs0 hσ hσ0 hσ1,
    P.goodKernel.mapDensity_positive hw hwp,
    (P.goodKernel.mapDensity_trace_le hw hwp).trans hwm,
    P.goodKernel_domination_subnormal hs hs0 hσ hσ0 hσ1 hw hwp A hdom,
    P.goodKernel_error_le real witness hr hw hrp hwp δ herr⟩

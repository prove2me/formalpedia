-- Prove2me | solution 1 for CVQKD.SecondSimplification.gaussianEveJoint_integrable_subnormal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:29.893172+00:00
-- url     : https://prove2.me/submissions/0763e1ae-afab-40d2-b5a2-9f21f49495f7

import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_bd.hex_42.Thm_CVQKD_VirtualSymmetry_integrable_gaussianDensity_joint

noncomputable section

/-! The literal Gaussian and finite-announcement reference laws for positive
fields with trace at most one. No component or flag is normalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
omit [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C] [SeparableSpace E]

theorem solution (n : ℕ) {s : L → ℝ}
    (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2 • σ p.1)
      (μ.prod volume) := by
  apply (integrable_gaussianDensity_joint n hs hs0).mono'
    ((measurable_gaussianDensity_comp n hs).aestronglyMeasurable.smul hσ.comp_fst)
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0, quasiMeasurePreserving_fst.ae hσ1] with p hp h0 h1
  change ‖gaussianDensity n (s p.1) p.2 • σ p.1‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (gaussianDensity_nonneg n hp _),
    show ‖σ p.1‖ = realTrace (σ p.1) from h0.traceNorm_eq]
  exact mul_le_of_le_one_right (gaussianDensity_nonneg n hp _) h1

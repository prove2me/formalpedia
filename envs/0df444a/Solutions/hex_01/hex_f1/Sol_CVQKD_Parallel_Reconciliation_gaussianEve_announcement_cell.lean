-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.gaussianEve_announcement_cell
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:57.951508+00:00
-- url     : https://prove2.me/submissions/ce486112-ae3e-4ed4-9ae7-ab4fd6e9bd49

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_45.hex_45.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_fubini
import Theorems.hex_bb.hex_24.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_fubini_symm
import Theorems.hex_65.hex_d8.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_integrable
import Theorems.hex_09.hex_ab.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_smul_fixed

noncomputable section

section
/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap

variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
private theorem gaussianEveJoint_positive (n : ℕ) {s : L → ℝ}
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) :
    ∀ᵐ p : L × Outcome n ∂μ.prod volume,
      Positive (gaussianDensity n (s p.1) p.2 • σ p.1) := by
  filter_upwards [quasiMeasurePreserving_fst.ae hs0,
    quasiMeasurePreserving_fst.ae hσ0] with p hp h0
  exact h0.smul (gaussianDensity_nonneg n hp _)
end CVQKD.Parallel.Reconciliation
end

/-! The finite public reference is constructed from its actual Gaussian cell
masses and arbitrary separable Eve fibers. Full joint integrability, both
positive Fubini interchanges, and normalization are derived here. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L C E : Type*} [MeasurableSpace L] [Fintype C]
  [MeasurableSpace C] [MeasurableSingletonClass C]
  {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
set_option linter.unusedSectionVars false

theorem solution (n : ℕ) {announce : Outcome n → C}
    (ha : Measurable announce) {s : L → ℝ} (hs : Measurable s)
    (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E}
    (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l))
    (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) (c : C) :
    densityIntegral ({y | announce y = c}.indicator (gaussianEveReference n s σ μ)) volume =
      announcementEveReference n announce s σ μ c := by
  let g : L × Outcome n → HermitianTC E :=
    fun p => if announce p.2 = c then gaussianDensity n (s p.1) p.2 • σ p.1 else 0
  have hc : MeasurableSet {p : L × Outcome n | announce p.2 = c} :=
    (measurableSet_singleton c).preimage (ha.comp measurable_snd)
  have hi : Integrable g (μ.prod volume) := by
    exact (gaussianEveJoint_integrable n hs hs0 hσ hσ0 hσ1).indicator hc
  have hp : ∀ᵐ p ∂μ.prod volume, Positive (g p) := by
    filter_upwards [gaussianEveJoint_positive n hs0 hσ0] with p h
    dsimp [g]
    split_ifs
    · exact h
    · exact positive_zero
  have hright : (fun y => densityIntegral (fun l => g (l,y)) μ) =
      {y | announce y = c}.indicator (gaussianEveReference n s σ μ) := by
    funext y
    by_cases hy : announce y = c
    · simp [g, hy, gaussianEveReference]
    · simp [g, hy]
  rw [← hright, densityIntegral_fubini_symm hi hp, ← densityIntegral_fubini hi hp]
  apply densityIntegral_congr_ae
  filter_upwards [hs0, hσ0] with l hl h0
  change densityIntegral (fun y => if announce y = c then
    gaussianDensity n (s l) y • σ l else 0) volume =
      gaussianCellMass n announce (s l) c • σ l
  have he : (fun y => if announce y = c then gaussianDensity n (s l) y • σ l else 0) =
      (fun y => gaussianCellDensity n announce (s l) c y • σ l) := by
    funext y
    simp only [gaussianCellDensity]
    split_ifs <;> simp
  rw [he]
  exact densityIntegral_smul_fixed (σ l) h0 (integrable_gaussianCellDensity n ha hl c)
    (Eventually.of_forall (gaussianCellDensity_nonneg n announce hl c))

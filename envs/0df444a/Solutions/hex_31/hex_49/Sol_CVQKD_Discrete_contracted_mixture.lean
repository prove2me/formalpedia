-- Prove2me | solution 1 for CVQKD.Discrete.contracted_mixture
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:49:34.375+00:00
-- url     : https://prove2.me/submissions/6cd917b1-5c42-4759-8a4a-287438f26314

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_ae.hex_4f.Def_CVQKD_Discrete_Assembly_Order
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_f8.hex_f1.Def_CVQKD_Discrete_Contracted_Pointwise
import Definitions.hex_81.hex_7a.Def_CVQKD_Discrete_Contracted_Wave
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_d3.hex_fe.Thm_CVQKD_Discrete_Instrument_mean_order
import Theorems.hex_17.hex_f5.Thm_CVQKD_Discrete_bounded_contracted
import Theorems.hex_84.hex_80.Thm_CVQKD_Discrete_bounded_indicator
import Theorems.hex_86.hex_0e.Thm_CVQKD_Discrete_bounded_protected
import Theorems.hex_ca.hex_41.Thm_CVQKD_Discrete_contracted_facts
import Theorems.hex_54.hex_ab.Thm_CVQKD_Discrete_pointwise_contracted
import Theorems.hex_9c.hex_61.Thm_CVQKD_Discrete_tested_square
import Theorems.hex_8f.hex_b2.Thm_CVQKD_Discrete_word_formula
import Theorems.hex_c0.hex_5e.Thm_CVQKD_Integration_actual_covariance_measurable
import Theorems.hex_65.hex_d8.Thm_CVQKD_Parallel_Reconciliation_gaussianEveJoint_integrable
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Integration
variable [SeparableSpace E]
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
  (D : Instrument (CanonicalCopy n) J E)
  (B : ParameterMatrix → CanonicalCopy n →L[ℂ] CanonicalCopy n)
  (hmB : AEStronglyMeasurable B (normalizedMeasure n η)) (hB : ∀ Λ, ‖B Λ‖ ≤ 1)
include hn h0 h1 hmB hB

theorem solution (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
    (U : J → ModeUnitary n) {G : Set ParameterMatrix} (hg : MeasurableSet G)
    {b : ParameterMatrix → ℂ} (hb : MemLp b 2 (normalizedMeasure n η)) {c : ℝ}
    (hc : (∫ Λ, ‖b Λ‖^2 ∂normalizedMeasure n η) ≤ c) {R : ℝ} (hR : 0 < R) :
    let μ := normalizedMeasure n η
    let f := fun z => D.emit (assembled T L U μ b (G.indicator (contractWave B (filteredWave n R))) z)
    ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ (c * filterConstant n L R) •
      operator (gaussianEveReference n bobVariance (contractedState D B) μ y) := by
  let μ := normalizedMeasure n η
  let _ : IsProbabilityMeasure μ := normalizedMeasure_probability n hn h0 h1
  obtain ⟨hm,hp,ht,hs⟩ := contracted_facts hn h0 h1 D B hmB hB
  have hj := gaussianEveJoint_integrable n actual_covariance_measurable.2.1 hs hm hp ht
  let F := G.indicator (contractWave B (filteredWave n R))
  have hw := bounded_indicator L (bounded_contracted L hmB hB
    (bounded_protected L hn h0 h1 hR)) hg
  have ha : ∀ᵐ y ∂volume, ∀ (r : Words n m) (j : J),
      MemLp (testedRow T L (U j) F r y) 2 μ :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun j => tested_square T L hw (U j) r
  dsimp only
  filter_upwards [hj.prod_left_ae,ha] with y hi hv
  let g := fun Λ => gaussianDensity n (bobVariance Λ) y • contractedState D B Λ
  have hq : ∀ᵐ Λ ∂μ, Positive (g Λ) := by
    filter_upwards [hp,hs] with Λ hΛ h
    exact hΛ.smul (gaussianDensity_nonneg n h y)
  have h0' := prefactor_nonnegative (n := n) L hR
  let w := fun r j => testedRow T L (U j) F r y
  have hu := D.mean_order w hb hv hc (hi.smul (prefactor n L R))
    (hq.mono (fun _ h => h.smul h0'))
    ((ae_parameter_posDef n h1).mono fun _ h => pointwise_contracted T L D U B G y h (by omega) (hB _) hR)
  change operator (∑ r, D.emit (coherentArray μ b (w r))) ≤ c • operator
    (densityIntegral (fun Λ => prefactor n L R • g Λ) μ) at hu
  rw [densityIntegral_smul hi hq h0',map_smul] at hu
  rw [word_formula _ (fun z => D.emit_positive _)]
  refine le_trans (smul_le_smul_of_nonneg_left hu (by positivity : 0 ≤ (Real.pi⁻¹)^n)) ?_
  rw [smul_smul,smul_smul]
  have he : ((Real.pi⁻¹)^n * c) * prefactor n L R = c * filterConstant n L R := by
    unfold prefactor
    rw [inv_pow]
    field_simp
  rw [he]
  exact le_rfl

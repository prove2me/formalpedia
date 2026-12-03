-- Prove2me | solution 1 for PositivityTheory.Xgn.QuotientUniformizationCharts.torus_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:10:03.464021+00:00
-- url     : https://prove2.me/submissions/1d66134e-c2d2-47a5-8424-f98ba6dccd81

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_43.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProject
import Definitions.hex_35.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVarStatement
import Definitions.hex_16.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorusStableSncChartsStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_56.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraicStatement
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_54.hex_c5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_QuotientUniformizationCharts
import Theorems.hex_07.hex_43.Thm_PositivityTheory_Xgn_QuotientUniformizationCharts_mem_ptsOver_iff
import Theorems.hex_83.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFormsGeneric_aeval_scale_ce8ed09d11e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotUnif Metric
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.QuotientUniformizationCharts
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.Xgn.QuotientUniformizationCharts
theorem _root_.solution {P : Ideal (MRing J)} (hP : IsMultiHomogIdeal P) {z : (Σ k, J k) → ℂ} (hz : z ∈ mcPts P)
    (b : K → ℂ) (hb : ∀ k, b k ≠ 0) : GroundTheory.Heights₂.Heights.LowerBoundFree.torusSmul b z ∈ mcPts P := by
  rw [← mem_ptsOver_iff] at hz ⊢
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hz.1 k
    exact ⟨i, mul_ne_zero (hb k) hi⟩
  · obtain ⟨S, hS, rfl⟩ := hP
    have hle : Ideal.span S ≤ RingHom.ker
        (aeval (GroundTheory.Heights₂.Heights.LowerBoundFree.torusSmul b z) : MRing J →ₐ[ℤ] ℂ).toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      obtain ⟨d, hd⟩ := hS g hg
      show aeval (fun p : Σ k, J k => b p.1 * z p) g = 0
      rw [GlobalTheory.CompanionTheory.Ar.LocVal.aeval_scale hd, hz.2 g (Ideal.subset_span hg), mul_zero]
    exact fun f hf => hle hf
end PositivityTheory.Xgn.QuotientUniformizationCharts

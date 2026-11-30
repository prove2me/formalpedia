-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.isCompact_unitBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:16:49.503786+00:00
-- url     : https://prove2.me/submissions/b5dfff27-66bf-4ff5-8cd6-d9ce871aa511

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_e4.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_blockSq_contDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo Topology Filter Set
open scoped Manifold
open GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth
theorem _root_.solution : IsCompact (unitBlocks K ι) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h : unitBlocks K ι = ⋂ k, (fun z : (Σ k, ι k) → ℂ => blockSq z k) ⁻¹' {1} := by
      ext z
      simp [unitBlocks]
    rw [h]
    exact isClosed_iInter fun k => isClosed_singleton.preimage (blockSq_contDiff (n := 0) k).continuous
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun z hz => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro ⟨k, i⟩
    have h1 : blockSq z k = 1 := (show ∀ k, blockSq z k = 1 from hz) k
    have h2 : ‖z ⟨k, i⟩‖ ^ 2 ≤ blockSq z k := by
      unfold blockSq
      exact Finset.single_le_sum (f := fun j => ‖z ⟨k, j⟩‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
    rw [h1] at h2
    nlinarith [norm_nonneg (z ⟨k, i⟩)]
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth.prMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:42.211119+00:00
-- url     : https://prove2.me/submissions/b903efb2-00d2-496d-9d71-52b39591671c

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointConjugateStatement
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointExistsUniqueEmbeddingStatement
import Definitions.hex_b8.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariant
import Theorems.hex_c3.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Flat_PlaceWeightSmooth_blockSq_smul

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
theorem _root_.solution (c : K → ℂ) (z : (Σ k, ι k) → ℂ) (hc : ∀ k, c k ≠ 0) :
    prMap (fun p => c p.1 * z p) = prMap z := by
  funext q
  have hq : c q.1 * (starRingEnd ℂ) (c q.1) ≠ 0 := mul_ne_zero (hc _) ((map_ne_zero _).mpr (hc _))
  have hn : ((‖c q.1‖ ^ 2 : ℝ) : ℂ) = c q.1 * (starRingEnd ℂ) (c q.1) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold prMap
  rw [blockSq_smul, Complex.ofReal_mul, hn, map_mul,
    show c q.1 * z ⟨q.1, q.2.1⟩ * ((starRingEnd ℂ) (c q.1) * (starRingEnd ℂ) (z ⟨q.1, q.2.2⟩)) =
      (c q.1 * (starRingEnd ℂ) (c q.1)) * (z ⟨q.1, q.2.1⟩ * (starRingEnd ℂ) (z ⟨q.1, q.2.2⟩)) by ring,
    mul_div_mul_left _ _ hq]
end GlobalTheory.CompanionTheory.Ar.Flat.PlaceWeightSmooth

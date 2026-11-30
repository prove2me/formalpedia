-- Prove2me | solution 1 for SheetDecomposition.mem_basicOpen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:44:48.688153+00:00
-- url     : https://prove2.me/submissions/5f31b1ba-7a0f-48f2-ba2d-194098d5b188

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Theorems.hex_aa.hex_ce.Thm_SheetDecomposition_spMap_fst_comp
import Theorems.hex_5d.hex_7c.Thm_SheetDecomposition_evalPt_top
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_top_le_preimage_basicOpen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.TangentOrigin
namespace SheetDecomposition
theorem _root_.solution {R : Type} [CommRing R] (φ : R →+* DualNumber ℂ) (r : Γ(Sp R, ⊤)) :
    ⊤ ≤ spMap φ ⁻¹ᵁ (Sp R).basicOpen r ↔ (φ ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom r)).fst ≠ 0 := by
  rw [top_le_preimage_iff, spMap_fst_comp, GlobalTheory.top_le_preimage_basicOpen_iff _ ⊤ r,
    valAt'_eq_evalPt _ _ le_rfl, evalPt_top]
  rfl
end SheetDecomposition

-- Prove2me | solution 1 for P2M_GlobalTheory_QuotStage_quotGram_eq_inv_toBlocks___97b714cd9b90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:14:22.504834+00:00
-- url     : https://prove2.me/submissions/7f5d4ade-721c-449f-9939-7816e0516d75

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_25.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotStages
import Theorems.hex_2a.hex_7e.Thm_GlobalTheory_HermFrame_isUnit_det_quotGram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.QuotStage
open Matrix
namespace GlobalTheory.QuotStage
theorem _root_.solution {m l : Type} [Fintype m] [Fintype l] [DecidableEq m]
    [DecidableEq l] (H : Matrix (m ⊕ l) (m ⊕ l) ℂ) (hH : IsUnit H.det)
    (hu : IsUnit (subGram H).det) : quotGram H = (H⁻¹.toBlocks₂₂)⁻¹ := by
  have hS : IsUnit (quotGram H).det := isUnit_det_quotGram hH hu
  letI iA : Invertible H.toBlocks₁₁ := invertibleOfIsUnitDet _ hu
  have hS' : IsUnit (H.toBlocks₂₂ - H.toBlocks₂₁ * ⅟H.toBlocks₁₁ * H.toBlocks₁₂).det := by
    rw [invOf_eq_nonsing_inv]; exact hS
  letI iS : Invertible (H.toBlocks₂₂ - H.toBlocks₂₁ * ⅟H.toBlocks₁₁ * H.toBlocks₁₂) :=
    invertibleOfIsUnitDet _ hS'
  letI iH : Invertible (fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂) :=
    fromBlocks₁₁Invertible _ _ _ _
  have h1 : H⁻¹ = ⅟(fromBlocks H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂) := by
    rw [invOf_eq_nonsing_inv, fromBlocks_toBlocks]
  rw [h1, invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₂₂, ← invOf_eq_nonsing_inv (⅟ _), invOf_invOf,
    quotGram, invOf_eq_nonsing_inv]
end GlobalTheory.QuotStage

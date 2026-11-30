-- Prove2me | solution 1 for GlobalTheory.ChernWeight.adaptedGram_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:04:46.976672+00:00
-- url     : https://prove2.me/submissions/89aa9a7c-e8dc-4d22-93a7-4ac9ae9c0f07

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
open GlobalTheory GlobalTheory.ChernWeight
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.ChernWeight
theorem _root_.solution {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
    {π : E → ι → ℂ} {A : E → Matrix (Fin n) (Fin n) ℂ} (hH : IsPosFrame U H)
    (hA : IsFlagFamily Y U π A) {y : E} (hy : y ∈ Y) : (adaptedGram H π A y).PosDef := by
  have h := hH.posDef _ (hA.mapsTo hy)
  have hu : IsUnit (A y)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hA.isUnit y hy)
  have e : (A y)ᵀᴴ = (A y)ᴴᵀ := by ext; rfl
  have := h.conjTranspose_mul_mul_same (B := (A y)ᵀᴴ) (mulVec_injective_iff_isUnit.2 hu.star)
  rw [conjTranspose_conjTranspose, e] at this
  exact this
end GlobalTheory.ChernWeight

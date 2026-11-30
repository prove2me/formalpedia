-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.cmat_mul_fromRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:34:41.118634+00:00
-- url     : https://prove2.me/submissions/3923034a-cc1b-49b0-8436-744cb6542e3f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution (γ : Sp g) (τ : Matrix (Fin g) (Fin g) ℂ) :
    cmat γ * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) =
      fromRows (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) * τ +
        γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) (den γ τ) := by
  have : cmat γ = fromBlocks (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)))
      (γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) (γ.mat.toBlocks₂₁.map (fun t : ℝ => (t : ℂ)))
      (γ.mat.toBlocks₂₂.map (fun t : ℝ => (t : ℂ))) := by
    rw [← fromBlocks_map, fromBlocks_toBlocks]; rfl
  rw [this, fromBlocks_mul_fromRows, den]
  simp
end GlobalTheory.SymplecticOrbit

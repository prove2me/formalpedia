-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.moeb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:00.589082+00:00
-- url     : https://prove2.me/submissions/7048d5aa-3342-4d8f-b505-f9898f88bd26

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Theorems.hex_41.hex_ba.Thm_GlobalTheory_SymplecticOrbit_cmat_inv_mul
import Theorems.hex_77.hex_e1.Thm_GlobalTheory_SymplecticOrbit_isUnit_den
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows_inv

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
theorem _root_.solution (γ : Sp g) {τ σ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) (hσ : IsSiegel σ)
    (h : moeb γ τ = moeb γ σ) : τ = σ := by
  have h1 := cmat_mul_fromRows_inv γ hτ
  rw [h, ← cmat_mul_fromRows_inv γ hσ] at h1
  have h2 := congrArg (cmat γ⁻¹ * ·) h1
  simp only [← Matrix.mul_assoc, cmat_inv_mul, Matrix.one_mul, fromRows_mul] at h2
  obtain ⟨h3, h4⟩ := fromRows_inj h2
  have h5 := congrArg (· * den γ τ) h3
  simp only [← h4, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_den γ hτ)), Matrix.mul_one] at h5
  exact h5
end GlobalTheory.SymplecticOrbit

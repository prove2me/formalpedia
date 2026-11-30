-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.cmat_mul_fromRows_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:15.47635+00:00
-- url     : https://prove2.me/submissions/8c8460ee-50a5-44d2-82e7-2ef8f8d5da72

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
import Theorems.hex_3d.hex_a5.Thm_GlobalTheory_SymplecticOrbit_cmat_mul_fromRows
import Theorems.hex_77.hex_e1.Thm_GlobalTheory_SymplecticOrbit_isUnit_den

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
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    cmat γ * fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) * (den γ τ)⁻¹ = fromRows (moeb γ τ) (1 : Matrix (Fin g) (Fin g) ℂ) := by
  rw [cmat_mul_fromRows, fromRows_mul, moeb,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_den γ hτ))]
end GlobalTheory.SymplecticOrbit

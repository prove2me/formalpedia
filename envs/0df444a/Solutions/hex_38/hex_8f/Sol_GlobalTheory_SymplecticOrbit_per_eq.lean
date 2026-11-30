-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.per_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:41.824834+00:00
-- url     : https://prove2.me/submissions/23a7fd5d-0f0a-46a9-9573-049a475a0f7a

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
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) :
    per τ x = (fun i => (x i : ℂ)) ᵥ* fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) := by
  rw [vecMul_fromRows, per]
  simp only [vecMul_one]
  rfl
end GlobalTheory.SymplecticOrbit

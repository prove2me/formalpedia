-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.inv_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:08:22.527936+00:00
-- url     : https://prove2.me/submissions/aeeb22c2-26e1-43f3-91c5-ef9fffe7966a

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
theorem _root_.solution (γ : Sp g) (hγ : ∀ i k, ∃ r : ℚ, γ.mat i k = r) (i k) :
    ∃ r : ℚ, (γ⁻¹).mat i k = r := by
  choose A hA using hγ
  have e : γ.mat = (Matrix.of A).map (Rat.castHom ℝ) := by ext i k; simp [hA]
  have hJ : (J (Fin g) ℚ).map (Rat.castHom ℝ) = J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h : (γ⁻¹).mat = -J (Fin g) ℝ * γ.matᵀ * J (Fin g) ℝ := SymplecticGroup.coe_inv γ
  refine ⟨(-J (Fin g) ℚ * (Matrix.of A)ᵀ * J (Fin g) ℚ) i k, ?_⟩
  rw [h, e, ← hJ, ← transpose_map, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    ← Matrix.map_mul, ← Matrix.map_mul]
  simp
end GlobalTheory.SymplecticOrbit

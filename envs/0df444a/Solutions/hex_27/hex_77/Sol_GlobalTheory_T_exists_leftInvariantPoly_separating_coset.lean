-- Prove2me | solution 1 for GlobalTheory.T.exists_leftInvariantPoly_separating_coset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:42:19.617486+00:00
-- url     : https://prove2.me/submissions/760cf85c-992d-4759-9be8-afbe8afaa5d9

import Mathlib
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCoset
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_88.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftInvariantPolySeparatingCosetStatement
import Theorems.hex_e7.hex_0d.Thm_GlobalTheory_ClassFin_exists_isInv_evC_one_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (Rey : MvPolynomial (ι × ι) ℂ →ₗ[ℂ] MvPolynomial (ι × ι) ℂ), IsQGroup Γ → IsReynolds Γ Rey → ∀ y : Matrix ι ι ℂ, y.det = 1 → y ∉ Γ → ∃ f, IsInv Γ f ∧ evC f 1 ≠ evC f y := by
  first | exact @GlobalTheory.ClassFin.exists_isInv_evC_one_ne | exact GlobalTheory.ClassFin.exists_isInv_evC_one_ne | (intros; apply GlobalTheory.ClassFin.exists_isInv_evC_one_ne <;> assumption)
end _root_.GlobalTheory.T

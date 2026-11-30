-- Prove2me | Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:00.307448+00:00
-- url     : https://prove2.me/theorems/1ffa5b1a-885d-431f-8b7a-8dca55cda2ba
-- title:
--   Flat Form Vertical Negative Imag Positive
-- statement:
--   Definitions and structural lemmas for Flat Form Vertical Negative Imag Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormVerticalNegativeImagPositive.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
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
namespace GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
def flatOfLin (T : Matrix (Fin g) (Fin g) ℂ) : (Fin g → ℂ) →ₗ[ℝ] Fl g where
  toFun := flatOf T
  map_add' x y := by
    funext k
    rcases k with i | i <;>
      simp [flatOf, Matrix.vecMul, dotProduct, Finset.sum_add_distrib, add_mul] <;> ring
  map_smul' c x := by
    funext k
    rcases k with i | i
    · simp [flatOf, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
    · simp [flatOf, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      simp only [mul_sub, Finset.mul_sum]
end GlobalTheory.FlatFibre



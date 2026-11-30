-- Prove2me | Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:12.32295+00:00
-- url     : https://prove2.me/theorems/b194fcb6-baf2-5abe-9faf-51c44b0d0736
-- title:
--   Flat Form Kernel Horizontal
-- statement:
--   Definitions and structural lemmas for Flat Form Kernel Horizontal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean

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
namespace GlobalTheory.FlatKernel
variable {g : ℕ}
def flatL (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g → ℂ) →ₗ[ℝ] Fl g where
  toFun := flatOf τ
  map_add' z w := by
    ext (i | i) <;> simp [flatOf, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' c z := by
    ext (i | i)
    · simp [flatOf, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
    · simp only [flatOf, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, Matrix.vecMul, dotProduct,
        smul_eq_mul, Complex.smul_re, Complex.smul_im, Finset.mul_sum, mul_sub]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [RingHom.id_apply]; ring
end GlobalTheory.FlatKernel



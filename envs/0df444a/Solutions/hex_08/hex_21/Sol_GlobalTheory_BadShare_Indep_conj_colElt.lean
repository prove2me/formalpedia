-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.conj_colElt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:49:04.620091+00:00
-- url     : https://prove2.me/submissions/ef7b3734-8598-4733-909d-7967adce4b3e

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution (n : Fin N) (w : Fin N → ZMod g) (hw : w n = 0) (h : GG g N) (a b : Fin N) :
    (h⁻¹ * colElt n w hw * h).val a b =
      (if a = b then 1 else 0) + (∑ c, (h⁻¹).val a c * w c) * h.val n b := by
  have e : (h⁻¹ * colElt n w hw * h).val =
      1 + (h⁻¹).val * Matrix.vecMulVec w (Pi.single n 1) * h.val := by
    rw [Units.val_mul, Units.val_mul]
    show (h⁻¹).val * (1 + Matrix.vecMulVec w (Pi.single n 1)) * h.val = _
    rw [mul_add, add_mul, mul_one, Units.inv_mul]
  rw [e, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
  simp [Matrix.mulVec, dotProduct]
end GlobalTheory.BadShare.Indep

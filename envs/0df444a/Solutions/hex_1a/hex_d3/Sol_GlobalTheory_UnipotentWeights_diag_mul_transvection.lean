-- Prove2me | solution 1 for GlobalTheory.UnipotentWeights.diag_mul_transvection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:23:43.93005+00:00
-- url     : https://prove2.me/submissions/b6852009-79cc-45a3-ae09-98507ba95593

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_34.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialRepTransvectionEntries
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TransvectionWeightVecExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.UnipotentWeights
namespace GlobalTheory.UnipotentWeights
theorem _root_.solution {n : ℕ} {i j : Fin n} (h : i ≠ j) (d : Fin n → ℂ) (hd : ∀ l, d l ≠ 0) (s : ℂ) :
    diagonal d * transvection i j s = transvection i j (s * d i / d j) * diagonal d := by
  ext a b
  simp only [transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.add_apply,
    diagonal_mul, mul_diagonal, single_apply, one_apply]
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb; simp [h]; field_simp [hd j]
  · by_cases hab : a = b <;> simp [ha, hb, hab]
  · subst hb; by_cases hab : a = j
    · subst hab; simp [h]
    · simp [ha, hab]
  · by_cases hab : a = b <;> simp [ha, hb, hab]
end GlobalTheory.UnipotentWeights

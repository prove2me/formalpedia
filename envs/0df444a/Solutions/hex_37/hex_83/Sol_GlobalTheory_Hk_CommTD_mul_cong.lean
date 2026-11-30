-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.mul_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:19:18.253129+00:00
-- url     : https://prove2.me/submissions/c92fea11-0a6e-4bf8-b510-4c647b8ffcdb

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_1b.hex_49.Thm_GlobalTheory_Hk_CommTD_zmod_of_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {N l : ℕ} (a b : Matrix (Fin 2) (Fin 2) ℤ) (ha : ((a 1 0 : ℤ) : ZMod (N * l)) = 0)
    (hb : ((b 1 0 : ℤ) : ZMod (N * l)) = 0) :
    (((a * b) 1 0 : ℤ) : ZMod (N * l)) = 0 ∧
      (((a * b) 0 0 : ℤ) : ZMod N) = ((a 0 0 : ℤ) : ZMod N) * ((b 0 0 : ℤ) : ZMod N) := by
  have hb' := (zmod_of_mul hb).1
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  rw [ha, hb, hb']
  constructor <;> ring
end GlobalTheory.Hk.CommTD

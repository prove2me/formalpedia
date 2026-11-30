-- Prove2me | Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:55:15.061136+00:00
-- url     : https://prove2.me/theorems/540a2b04-79b3-59f1-9366-99d1dda96a07
-- title:
--   Hecke Operator Commutes Diamond
-- statement:
--   Definitions and structural lemmas for Hecke Operator Commutes Diamond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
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
namespace GlobalTheory.Hk.CommTD
def tri (q : ℕ) : Option (Fin q) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(q : ℤ), 0; 0, 1]
  | some u => !![1, ((u : ℕ) : ℤ); 0, (q : ℤ)]
theorem tri_det (q : ℕ) (x : Option (Fin q)) : (tri q x).det = q := by
  cases x <;> simp [tri, Matrix.det_fin_two_of]
def rep (q : ℕ) (w : SL(2, ℤ)) : Option (Fin q) → Matrix (Fin 2) (Fin 2) ℤ
  | none => w.1 * tri q none
  | some u => tri q (some u)
theorem rep_det (q : ℕ) (w : SL(2, ℤ)) (x : Option (Fin q)) : (rep q w x).det = q := by
  cases x with
  | none => simp [rep, Matrix.det_mul, tri_det]
  | some u => exact tri_det q (some u)
end GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
end GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
def repG {q : ℕ} (hq : 0 < q) (w : SL(2, ℤ)) (x : Option (Fin q)) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix (rep q w x)) (by
    rw [← RingHom.map_det, rep_det]; simpa using hq.ne')
def diagG {q : ℕ} (hq : 0 < q) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(q : ℝ), 0; 0, 1] (by
    simp [Matrix.det_fin_two_of]; exact hq.ne')
end GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
end GlobalTheory.Hk.CommTD



-- Prove2me | Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:37.387807+00:00
-- url     : https://prove2.me/theorems/ae81de6e-56c2-5f83-90c8-602e2edb6658
-- title:
--   Mul Mem Sq Of Smul Eq Zero
-- statement:
--   Definitions and structural lemmas for Mul Mem Sq Of Smul Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
section Hopf
variable {R : Type} [CommRing R] {T : Type} [CommGroup T]
end Hopf
section Lat
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
def resMap (toN : W → T) : (T → R) →ₗ[R] (W → Ω) where
  toFun f a := ((f (toN a) : R) : Ω)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end Lat
section Th
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]
  [AddCommGroup W] {A : Subalgebra R (T → R)} {L : Type} [AddCommGroup L] [Module R L] {r : ℕ}
end Th
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg



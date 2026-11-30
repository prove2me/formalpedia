-- Prove2me | Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFinite
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPointsGenericFinite
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:59:48.317353+00:00
-- url     : https://prove2.me/theorems/1ed6dd38-4787-4c33-844c-e1bcb3c4a1e5
-- title:
--   Dual Points Generic Finite
-- statement:
--   Definitions and structural lemmas for Dual Points Generic Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPointsGenericFinite.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory
def dualOfDerivation {K A k : Type} [Field K] [CommRing A] [Algebra K A] [Field k] [Algebra K k]
    [Algebra A k] [IsScalarTower K A k] (D : Derivation K A k) : A →ₐ[K] DualNumber k where
  toFun a := TrivSqZeroExt.inl (algebraMap A k a) + TrivSqZeroExt.inr (D a)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [Derivation.leibniz, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' t := by
    ext
    · simp [IsScalarTower.algebraMap_apply K A k, TrivSqZeroExt.algebraMap_eq_inl']
    · simp [TrivSqZeroExt.algebraMap_eq_inl']
end GlobalTheory



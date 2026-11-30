-- Prove2me | Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:08:03.844806+00:00
-- url     : https://prove2.me/theorems/8581b4fb-18c7-4232-b712-d11251d8b203
-- title:
--   Exists Separability Element Of Trace Nondegenerate
-- statement:
--   Definitions and structural lemmas for Exists Separability Element Of Trace Nondegenerate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparabilityElementOfTraceNondegenerate.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
namespace GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
noncomputable def trL : A →ₗ[ℤ] ℤ := LinearMap.trace ℤ A ∘ₗ LinearMap.mul ℤ A
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ A)
noncomputable def gram : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k l => trL (b k * b l)
noncomputable def dualD (l : Fin n) : A := ∑ m, (gram b).adjugate m l • b m
section Nondeg
variable (hnd : ∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0)
include hnd
end Nondeg
end GlobalTheory.TraceCasimir



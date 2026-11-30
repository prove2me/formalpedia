-- Prove2me | Definitions.hex_da.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardFiberEqOfSumEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardFiberEqOfSumEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:01.98922+00:00
-- url     : https://prove2.me/theorems/da5a92c5-f551-4e2f-8aeb-cda03f1efa8a
-- title:
--   Card Fiber Eq Of Sum Eq
-- statement:
--   Definitions and structural lemmas for Card Fiber Eq Of Sum Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardFiberEqOfSumEq.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.CharDeg
def posMonoid {Λ : Type} [CommGroup Λ] (d : Λ →* Multiplicative ℤ) : Submonoid Λ where
  carrier := {x | x = 1 ∨ 0 < Multiplicative.toAdd (d x)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · left; simp
    · right; simpa using hb
    · right; simpa using ha
    · right; simp only [map_mul, toAdd_mul]; omega
noncomputable def res {Λ : Type} [CommGroup Λ] (d : Λ →* Multiplicative ℤ) (χ : Λ →* ℂˣ) :
    posMonoid d →* ℂ :=
  (Units.coeHom ℂ).comp (χ.comp (posMonoid d).subtype)
end GlobalTheory.CharDeg



-- Prove2me | Definitions.hex_bb.hex_21.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_HasSmithOfOne
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_HasSmithOfOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:42.296153+00:00
-- url     : https://prove2.me/theorems/bb21faf2-6f5a-4a2b-b199-877d3712c273
-- title:
--   Has Smith Of One
-- statement:
--   Definitions and structural lemmas for Has Smith Of One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/HasSmithOfOne.lean

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R]
def HasSmith {a : ℕ} (Φ : Matrix (Fin a) (Fin a) R) : Prop :=
  ∃ (U V : Matrix (Fin a) (Fin a) R) (d : Fin a → R), IsUnit U.det ∧ IsUnit V.det ∧
      Φ = U * diagonal d * V ∧ ∀ i j, i ≤ j → d i ∣ d j
def consEquiv (a : ℕ) : Fin (a + 1) ≃ Unit ⊕ Fin a where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by rcases i with _ | i <;> simp
end KStar.Selmer



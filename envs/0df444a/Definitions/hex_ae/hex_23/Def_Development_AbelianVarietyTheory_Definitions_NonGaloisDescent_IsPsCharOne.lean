-- Prove2me | Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:53.836993+00:00
-- url     : https://prove2.me/theorems/ae23966b-e3b1-44cf-8e84-20e0c5eb2188
-- title:
--   Is Ps Char One
-- statement:
--   Definitions and structural lemmas for Is Ps Char One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsPsCharOne.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.PsChar
variable {M A : Type*} [Monoid M] [CommRing A]
noncomputable def alt (T : M → A) : (n : ℕ) → (Fin n → M) → A
  | 0, _ => 1
  | n + 1, x => T (x 0) * alt T n (Fin.tail x) - ∑ i : Fin n, alt T n (Function.update (Fin.tail x) i (x 0 * Fin.tail x i))
structure IsPsChar (d : ℕ) (T : M → A) : Prop where
  one : T 1 = d
  comm : ∀ x y, T (x * y) = T (y * x)
  alt_eq_zero : ∀ x : Fin (d + 1) → M, alt T (d + 1) x = 0
end GlobalTheory.PsChar



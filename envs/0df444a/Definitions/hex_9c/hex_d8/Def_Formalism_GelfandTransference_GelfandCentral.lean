-- Prove2me | Definitions.hex_9c.hex_d8.Def_Formalism_GelfandTransference_GelfandCentral
-- name    : Formalism_GelfandTransference_GelfandCentral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:19.20005+00:00
-- url     : https://prove2.me/theorems/9cd8db2c-3fa8-5683-9863-fec07c3a3ca3
-- title:
--   Gelfand Central
-- statement:
--   Definitions and structural lemmas for Gelfand Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GelfandTransference/GelfandCentral.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.HadamardInequality
def GlRel {A : Type} [Ring A] {n : ℕ} (E : Fin n → Fin n → A) : Prop :=
  ∀ a b c d : Fin n, E a b * E c d - E c d * E a b =
    (if b = c then E a d else 0) - (if d = a then E c b else 0)
def epow {A : Type} [Ring A] {n : ℕ} (E : Fin n → Fin n → A) : ℕ → Fin n → Fin n → A
  | 0, a, b => if a = b then 1 else 0
  | k + 1, a, b => ∑ c, E a c * epow E k c b
def etr {A : Type} [Ring A] {n : ℕ} (E : Fin n → Fin n → A) (k : ℕ) : A := ∑ a, epow E k a a
def GelfandCentral : Prop :=
  ∀ (A : Type) [Ring A] (n : ℕ) (E : Fin n → Fin n → A), GlRel E →
    ∀ (k : ℕ) (c d : Fin n), etr E k * E c d = E c d * etr E k
def HighestDiag : Prop :=
  ∀ (A M : Type) [Ring A] [AddCommGroup M] [Module A M] (n : ℕ) (E : Fin n → Fin n → A),
    GlRel E → ∀ (ν : Fin n → ℤ) (v : M),
    (∀ a b : Fin n, a < b → E a b • v = 0) → (∀ a : Fin n, E a a • v = ν a • v) →
    ∀ (k : ℕ) (a : Fin n),
      epow E (k + 1) a a • v =
        (ν a + (n : ℤ) - 1 - (a : ℤ)) • (epow E k a a • v) -
          ∑ b ∈ univ.filter (fun b : Fin n => a < b), epow E k b b • v
end Formalism.HadamardInequality



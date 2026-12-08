-- Prove2me | Definitions.hex_b8.hex_04.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ComputableBounds
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ComputableBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:16.699804+00:00
-- url     : https://prove2.me/theorems/b8046cca-0050-50c4-a542-bba17027e4e7
-- title:
--   Computable bounds
-- statement:
--   Asserts there is a computable function of $(g,d,n)$ giving the constant for which the stable model bounds hold whenever $1/(n+1) \le \varepsilon$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:313

import Mathlib
import Definitions.hex_b0.hex_e6.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_BoundsWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open Module NumberField IsDedekindDomain SmoothCurve

def ComputableBounds : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  BoundsWith g d ε (A (g, d, n))



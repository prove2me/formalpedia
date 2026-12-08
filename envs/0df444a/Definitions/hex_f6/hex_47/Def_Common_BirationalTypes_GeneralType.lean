-- Prove2me | Definitions.hex_f6.hex_47.Def_Common_BirationalTypes_GeneralType
-- name    : Common_BirationalTypes_GeneralType
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:24.876701+00:00
-- url     : https://prove2.me/theorems/f647f5a5-a999-5c90-9113-c58c085d2db7
-- title:
--   General type field extension
-- statement:
--   A predicate that a field is finitely generated over a base field and has a transcendence basis with dual derivations and regular elements satisfying positivity and nonvanishing conditions.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:78 (identical copy shared by ShafarevichVarieties.lean, UniformBombieriLang.lean)

import Mathlib
import Definitions.hex_fa.hex_b5.Def_Common_BirationalTypes_Regular

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace BirationalTypes
open MvPolynomial
section forms
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)



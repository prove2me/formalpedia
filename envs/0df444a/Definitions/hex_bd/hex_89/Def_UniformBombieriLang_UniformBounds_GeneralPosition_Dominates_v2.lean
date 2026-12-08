-- Prove2me | Definitions.hex_bd.hex_89.Def_UniformBombieriLang_UniformBounds_GeneralPosition_Dominates_v2
-- name    : UniformBombieriLang_UniformBounds_GeneralPosition_Dominates_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:54.035487+00:00
-- url     : https://prove2.me/theorems/bd8940ef-399e-57a5-b6a1-f083236f5884
-- title:
--   Dominates a general-type variety
-- statement:
--   A predicate saying $X$ has a function field with degree-bounded data generating a nontrivial subfield of general type.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:69

import Mathlib
import Definitions.hex_f6.hex_47.Def_Common_BirationalTypes_GeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
noncomputable section
namespace UniformBounds.GeneralPosition
open MvPolynomial IntermediateField
section
variable {k : Type} [Field k] {N : ℕ}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ Common.BirationalTypes.GeneralType k W



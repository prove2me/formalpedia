-- Prove2me | Definitions.hex_7c.hex_b9.Def_EffectiveSubspace_Arithmetic_Roth_Subspace_Frames_v2
-- name    : EffectiveSubspace_Arithmetic_Roth_Subspace_Frames_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:19.85335+00:00
-- url     : https://prove2.me/theorems/7cb917be-878d-5e63-8c94-b633508e083b
-- title:
--   Frames of linear forms
-- statement:
--   A predicate saying that the chosen linear forms are linearly independent at each infinite place and each place in a finite set.
-- source:
--   alpo.ge/statements_only, EffectiveSubspace.lean:38

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace EffectiveSubspace
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def Frames {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧ ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)



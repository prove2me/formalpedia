-- Prove2me | Definitions.hex_c0.hex_4d.Def_ClassGroupsAndFields_CountingFields_index
-- name    : ClassGroupsAndFields_CountingFields_index
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:34.623252+00:00
-- url     : https://prove2.me/theorems/c04d2e7c-c165-5b4d-8843-4c80c4ffd212
-- title:
--   Index of a Galois element on a field
-- statement:
--   For a number field $K$ and an automorphism $\sigma$ of the algebraic closure, the sum over cycles of the permutation induced on embeddings of $K$ of (cycle length minus one).
-- source:
--   alpo.ge/statements_only, ClassGroupsAndFields.lean:36

import Mathlib
import Definitions.hex_2d.hex_f8.Def_ClassGroupsAndFields_CountingFields_instNumberFieldSubtypeAlgebraicClosureRatMemIntermediateFieldValFiniteDimensional_classGroupsAndFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace ClassGroupsAndFields
section
noncomputable section
namespace CountingFields
open NumberField Module

open Classical in
def index (K : Subfields) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum



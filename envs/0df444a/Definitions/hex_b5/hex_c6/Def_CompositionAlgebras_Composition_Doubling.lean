-- Prove2me | Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
-- name    : CompositionAlgebras_Composition_Doubling
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:18:08.032853+00:00
-- url     : https://prove2.me/theorems/b5c61184-6430-4557-8544-fb1f8723f0d9
-- title:
--   Doubling
-- statement:
--   Definitions and structural lemmas for Doubling, from Bryan Ehrlich (ehrlich-b/composition-algebras; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Euclidean composition algebras over the reals: Hurwitz's theorem, octonions, and Cayley-Dickson doubling development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/Doubling.lean

import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
set_option autoImplicit true
set_option linter.style.longLine false
namespace CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
structure IsCompSubalgebra (A : Submodule ℝ C) : Prop where
  /-- The subalgebra contains the unit. -/
  one_mem : (1 : C) ∈ A
  /-- The subalgebra is closed under multiplication. -/
  mul_mem : ∀ ⦃a : C⦄, a ∈ A → ∀ ⦃b : C⦄, b ∈ A → a * b ∈ A
  /-- The subalgebra is closed under conjugation. -/
  cstar_mem : ∀ ⦃a : C⦄, a ∈ A → cstar a ∈ A
namespace IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA hu
include hnu
omit hnu
include hnu
end IsCompSubalgebra
end CompositionAlgebra



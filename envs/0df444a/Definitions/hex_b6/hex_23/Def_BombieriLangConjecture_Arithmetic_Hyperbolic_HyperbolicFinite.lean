-- Prove2me | Definitions.hex_b6.hex_23.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_HyperbolicFinite
-- name    : BombieriLangConjecture_Arithmetic_Hyperbolic_HyperbolicFinite
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:47.375289+00:00
-- url     : https://prove2.me/theorems/b6232552-5bdf-5664-9d2e-6b4ba30d3d7d
-- title:
--   Finiteness for hyperbolic varieties
-- statement:
--   Asserts that for a projective variety over a number field with no nonconstant entire curve, the set of rational points over any number field is finite.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:174

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
open MvPolynomial Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic

def HyperbolicFinite : Prop := ∀ (k : Type) [Field k] [NumberField k] [Algebra k ℂ] (N : ℕ)
  (G : Set (MvPolynomial (Fin N) k)), (∀ g ∈ G, ∃ e, g.IsHomogeneous e) →
  (∀ f : ℂ → Fin N → ℂ, Differentiable ℂ f → (∀ z, f z ≠ 0 ∧ ∀ g ∈ G, aeval (f z) g = 0) →
    ∀ z w i j, f z i * f w j = f z j * f w i) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F],
    {x : Projectivization F (Fin N → F) | ∀ g ∈ G, aeval x.rep g = 0}.Finite



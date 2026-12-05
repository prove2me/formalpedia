-- Prove2me | Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal
-- name    : WeilConjectures_TraceFormula_AdditivityCompactLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:51.729634+00:00
-- url     : https://prove2.me/theorems/4a44fc6a-0987-563e-8e6a-712dfa390189
-- title:
--   Locally projective morphisms
-- statement:
--   For a field $K$ and a morphism of schemes $p:X'\to X$, `LocallyProjective K p` says: every point $x\in X$ lies in the image of an open immersion $u:\operatorname{Spec}A\to X$, with $A$ a finitely generated $K$-algebra, such that the base change $X'\times_X\operatorname{Spec}A\to\operatorname{Spec}A$ factors as a closed immersion into projective space $\mathbb P^N_A$ followed by the structure map.
-- source:
--   Auxiliary definition of this formalization (a local form of projectivity over a field). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_74.Def_WeilConjectures_TraceFormula_AdditivityCompactDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally projective morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

/-- Over a field `K`, `p` is locally projective: locally on the target `Spec A` (`A` of finite type over `K`), `p` is a closed subscheme of some `ℙ^N_A`. -/
def LocallyProjective (K : Type) [Field K] {X X' : Scheme.{0}} (p : X' ⟶ X) : Prop :=
  ∀ x : X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.FiniteType K A)
    (u : Spec (.of A) ⟶ X) (_ : IsOpenImmersion u) (N : ℕ) (jP : pullback u p ⟶ PN A N)
    (_ : IsClosedImmersion jP), x ∈ Set.range u ∧ jP ≫ PN.toSpec A N = pullback.fst u p

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

end WeilConjectures.TraceFormula.Additivity



-- Prove2me | Definitions.hex_f6.hex_15.Def_WeilConjectures_CurveTrace_PerfectActionCurveModelHeavy2
-- name    : WeilConjectures_CurveTrace_PerfectActionCurveModelHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:29:18.075829+00:00
-- url     : https://prove2.me/theorems/f61566b2-156e-5a31-9c7a-db6b75e043b2
-- title:
--   The group complex of a curve has finite cohomology
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed; let $G$ be a finite group acting on a constructible torsion sheaf $A$ on $X_{ét}$, killed by $n\ne0$ with $n$ invertible in $k$, such that at every point of $X$ the stalk of $A$ is an injective $\mathbb Z/n[G]$-module. Every cohomology group of the group complex is finite (`finite_cohomology`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGroupHomBoundsHeavy2
import Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel

attribute [local instance] WeilConjectures.CurveTrace.ActionCurveModel.finite_algebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The group complex of a curve has finite cohomology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.ActionCurveModel

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G : Type} [Group G] [Finite G] (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) [NeZero n] (hA : n • 𝟙 A.V = 0)
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))
  (hc : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)

include c hi hc hn in
theorem finite_cohomology (q : ℕ) : Finite ((complex A n hA).homology (q : ℤ)) := by
  let B := MonoidAlgebra (ZMod n) G
  have := FiniteHom.groupHom_finite c A n hA hi hc hn (ModuleCat.of B B) q
  exact finite_homology_of_regular_hom B (complex A n hA) (q : ℤ)

end WeilConjectures.CurveTrace.ActionCurveModel



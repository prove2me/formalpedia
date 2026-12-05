-- Prove2me | Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel
-- name    : WeilConjectures_CurveTrace_PerfectActionCurveModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:27:54.290296+00:00
-- url     : https://prove2.me/theorems/0c716699-2c08-5d54-93a0-8360084fba1b
-- title:
--   The group complex of a sheaf with a finite group action on a curve
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed; let $G$ be a finite group acting on a constructible torsion sheaf $A$ on $X_{ét}$, killed by $n\ne0$ with $n$ invertible in $k$, such that at every point of $X$ the stalk of $A$ is an injective $\mathbb Z/n[G]$-module. `complex A n hA`: the normalized Godement complex of $A$, a complex of $\mathbb Z/n[G]$-modules computing $R\Gamma(X,A)$; $\mathbb Z/n[G]$ is finite (local instance).
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a2.hex_db.Def_WeilConjectures_CurveTrace_PerfectFiniteModelAlgebra
import Definitions.hex_8e.hex_02.Def_WeilConjectures_CurveTrace_PerfectRegularHomCohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The group complex of a sheaf with a finite group action on a curve -/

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

/-- The normalized Godement complex of a sheaf with group action, as a complex of group-ring modules. -/
abbrev complex := Godement.Normalized.groupComplex X A.V n hA A.ρ

local instance finite_algebra : Finite (MonoidAlgebra (ZMod n) G) :=
  GroupAlgebra.finiteAlgebra (ZMod n) G

end WeilConjectures.CurveTrace.ActionCurveModel



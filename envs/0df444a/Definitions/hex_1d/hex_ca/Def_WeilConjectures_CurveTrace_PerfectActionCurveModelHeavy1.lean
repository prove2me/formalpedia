-- Prove2me | Definitions.hex_1d.hex_ca.Def_WeilConjectures_CurveTrace_PerfectActionCurveModelHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectActionCurveModelHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:37:23.660079+00:00
-- url     : https://prove2.me/theorems/1dca58fa-fa8a-57af-ba41-7a57bb369fad
-- title:
--   The group complex of a curve has cohomology in degrees at most two
-- statement:
--   Let $X$ be an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ proper and smooth of relative dimension $1$, with $k$ algebraically closed; let $G$ be a finite group acting on a constructible torsion sheaf $A$ on $X_{ét}$, killed by $n\ne0$ with $n$ invertible in $k$, such that at every point of $X$ the stalk of $A$ is an injective $\mathbb Z/n[G]$-module. The cohomology of the group complex vanishes in degrees $>2$, and its $2$-cycles form an injective $\mathbb Z/n[G]$-module (`zero_cohomology`, `last_cycles`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e8.hex_c5.Def_WeilConjectures_CurveTrace_PerfectGroupHomBoundsHeavy1
import Definitions.hex_0c.hex_71.Def_WeilConjectures_CurveTrace_PerfectActionCurveModel

attribute [local instance] WeilConjectures.CurveTrace.ActionCurveModel.finite_algebra

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The group complex of a curve has cohomology in degrees at most two -/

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
theorem zero_cohomology (q : ℕ) (hq : 2 < q) : Subsingleton ((complex A n hA).homology (q : ℤ)) := by
  let B := MonoidAlgebra (ZMod n) G
  have := FiniteHom.groupHom_zero_above_two c A n hA hi hc hn (ModuleCat.of B B) q hq
  exact zero_homology_of_regular_hom B (complex A n hA) (q : ℤ)

include c hi hc hn in
theorem last_cycles : Module.Injective (MonoidAlgebra (ZMod n) G)
    (LinearMap.ker ((complex A n hA).d 2 3).hom) := by
  let B := MonoidAlgebra (ZMod n) G
  let K := complex A n hA
  let : Injective (K.X 2) := Godement.Normalized.group_injective X A.V n hA A.ρ 2 hi
  let : Module.Injective B (K.X 2) := Module.injective_module_of_injective_object B (K.X 2)
  apply injective_cycles_of_hom_exact K 2
  intro I
  let P : ModuleCat.{0} B := ModuleCat.of B (B ⧸ I)
  let : Finite (B ⧸ I) := Finite.of_surjective I.mkQ I.mkQ_surjective
  let : Finite P := inferInstanceAs (Finite (B ⧸ I))
  let H := ((moduleLinearHom P).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have : Subsingleton (H.homology 3) := FiniteHom.groupHom_zero_above_two c A n hA hi hc hn P 3 (by omega)
  exact (H.exactAt_iff_isZero_homology 3).2 (AddCommGrpCat.isZero_iff_subsingleton.2 this)

end WeilConjectures.CurveTrace.ActionCurveModel



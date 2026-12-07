-- Prove2me | Definitions.hex_e8.hex_c5.Def_WeilConjectures_CurveTrace_PerfectGroupHomBoundsHeavy1
-- name    : WeilConjectures_CurveTrace_PerfectGroupHomBoundsHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:16:31.802039+00:00
-- url     : https://prove2.me/theorems/e8c5a12a-fa4c-57f7-b7e5-c4be4f1ca6cf
-- title:
--   Linear maps into the group complex: vanishing above degree two
-- statement:
--   In the same setting, the cohomology of $\operatorname{Hom}_{\mathbb Z/n[G]}(P,-)$ of the group complex vanishes in degrees $>2$ (`groupHom_zero_above_two`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 83.10 (tag 03SC): for a torsion sheaf on a separated finite type scheme of dimension $\le1$ over an algebraically closed field, $H^q=0$ for $q>2$ and $H^q$ is finite for constructible coefficients prime to the characteristic, p. 156. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_73.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteHomCurveBoundsHeavy1
import Definitions.hex_bf.hex_21.Def_WeilConjectures_CurveTrace_PerfectGroupHomBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Linear maps into the group complex: vanishing above degree two -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FiniteHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  {G : Type} [Monoid G] [Finite G] (A : Action (SmallEtaleAbelianSheaf X) G)
  (n : ℕ) (hA : n • 𝟙 A.V = 0) [Finite (MonoidAlgebra (ZMod n) G)]
  (hi : ∀ x : X, Injective (TorsionActions.throughModule (sf (Godement.point X x)) n A.V hA A.ρ))
  (hconstruct : IsConstructibleTorsion A.V) (hn : (n : k) ≠ 0)
  (P : ModuleCat.{0} (MonoidAlgebra (ZMod n) G)) [Finite P]

include c hi hconstruct hn in
theorem groupHom_zero_above_two (q : ℕ) (hq : 2 < q) :
    Subsingleton ((((moduleLinearHom P).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (Godement.Normalized.groupComplex X A.V n hA A.ρ)).homology (q : ℤ)) := by
  have := curve_cohomology_above_two c (moduleAction n G P) A hconstruct n hn hA q hq
  exact (groupHomCohomologyEquiv A n hA hi P q).toEquiv.subsingleton

variable {L : SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] [Finite M]
  (R : FiniteFrameCover L M) [NeZero n]

end WeilConjectures.CurveTrace.FiniteHom



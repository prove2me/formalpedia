-- Prove2me | Definitions.hex_3b.hex_7a.Def_WeilConjectures_Etale_O4e8mtiotaHeavy2
-- name    : WeilConjectures_Etale_O4e8mtiotaHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-04T01:59:52.00892+00:00
-- url     : https://prove2.me/theorems/3b7a3803-ad47-5aa7-9c18-33f5ba011dbf
-- title:
--   Model traces of a chart and of its restriction along a finite map
-- statement:
--   For a proper locally projective $g:X\to\operatorname{Spec}K$ and a chart datum $D$ on an open $\iota:W\to X$: `o4e8mtι` is the model trace of $D$ at level $\nu$ read in the model $(X,\iota,g)$; `o4e8mtι'` is the model trace of the chart $b\circ D.u$ on an open $\iota':W'\to X$ (with $b:W'\to W$ finite flat and a finite model $a'$), read in the model $(X,1\circ\iota',g)$.\n\n**Formalization Note.** This bundle holds only these two traces; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b)–c), pp. 359–360 (condition (Var 3), $e=0$); SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_38.Def_WeilConjectures_CurveTrace_Nonreduced_HigherFibreClass
import Definitions.hex_8a.hex_c2.Def_WeilConjectures_Etale_Sq10Restrict
import Definitions.hex_ee.hex_2f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionSection
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_27.hex_45.Def_WeilConjectures_Etale_O4e8shEqHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Model traces of a chart and of its restriction along a finite map -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.Etale.TorsionColim

open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The model trace of the chart datum `D` at level `ν`, read in the model `(X, ι, g)`. -/
noncomputable def o4e8mtι (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) {X W : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g) (ν : ℕ) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek ι).obj (const W (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν :=
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  o4e8mtl ℓ hℓ d ({ P := X, j := ι, p := g, fac := rfl } : Model (ι ≫ g)) hproj D.u hu D.a D.ha ν

set_option backward.isDefEq.respectTransparency.types false in

/-- The model trace of the chart `b ≫ D.u` on `W'`, read in the model `(X, 𝟙 ≫ ι', g)`. -/
noncomputable def o4e8mtι' (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (d : ℕ) {X W : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (ι : W ⟶ X) [IsOpenImmersion ι] (D : ChartDatum K d (𝟙 X) g ι)
    {W' : Scheme.{0}} (ι' : W' ⟶ X) [IsOpenImmersion ι']
    (b : W' ⟶ W) [IsFinite b] [Flat b] [LocallyOfFinitePresentation b] [TopologicalSpace.NoetherianSpace W']
    (a' : Model (b ≫ D.u)) [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (hu : D.u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ g)
    (fac'' : (𝟙 W' ≫ ι') ≫ g = (𝟙 W' ≫ b) ≫ ι ≫ g) (afac : a'.j ≫ a'.p = (𝟙 W' ≫ b) ≫ D.u) (ν : ℕ) :
    (Sheaf.functorH.{1, 1} (smallEtaleSiteTopology X) (2 * d)).obj ((shriek (𝟙 W' ≫ ι')).obj (const W' (Lam.{0} ℓ ν))) ⟶ Lam.{0} ℓ ν :=
  haveI : LocallyQuasiFinite (𝟙 W' ≫ b) := inferInstance
  o4e8mtl ℓ hℓ d ({ P := X, j := 𝟙 W' ≫ ι', p := g, fac := fac'' } : Model ((𝟙 W' ≫ b) ≫ ι ≫ g)) hproj
    ((𝟙 W' ≫ b) ≫ D.u) (by rw [Category.assoc, hu])
    ({ P := a'.P, j := a'.j, p := a'.p, fac := afac } : Model ((𝟙 W' ≫ b) ≫ D.u)) ha' ν

end WeilConjectures.Etale



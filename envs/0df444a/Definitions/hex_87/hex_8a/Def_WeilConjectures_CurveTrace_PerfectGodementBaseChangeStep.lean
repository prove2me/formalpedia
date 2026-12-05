-- Prove2me | Definitions.hex_87.hex_8a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeStep
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeStep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:22.220104+00:00
-- url     : https://prove2.me/theorems/878a33e3-4f78-56d1-b095-c1679e3e050a
-- title:
--   Skyscraper components under an isomorphism
-- statement:
--   For an isomorphism $f$ and $x\in X$: `fibreSquare`: stalks at $f(x)$ and of $f^{*}$ at $x$ agree; `componentMate`, `componentBaseChange`, `componentBaseChangeMap`: the induced comparison of skyscraper components, natural and compatible with units.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_56.Def_WeilConjectures_CurveTrace_PerfectCanonicalPointTransport
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Skyscraper components under an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Functor
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (x : X)

/-- The square comparing stalks at `f x` and stalks of pullbacks at `x`. -/
def fibreSquare : TwoSquare (smallEtalePullback f) (sf (point Y (f x)))
    (sf (point X x)) (𝟭 Ab.{1}) :=
  (canonicalFibrePullbackIso f x).inv

/-- The mate comparison of skyscraper functors along an isomorphism. -/
def componentMate : (point Y (f x)).skyscraperSheafFunctor ⋙ smallEtalePullback f ⟶
    (point X x).skyscraperSheafFunctor :=
  (mateEquiv ((point Y (f x)).skyscraperSheafAdjunction (A := Ab.{1}))
    ((point X x).skyscraperSheafAdjunction (A := Ab.{1})) (fibreSquare f x)).natTrans

/-- The comparison of skyscraper components along an isomorphism. -/
def componentBaseChange : component Y (f x) ⋙ smallEtalePullback f ⟶
    smallEtalePullback f ⋙ component X x :=
  (Functor.associator (sf (point Y (f x))) (point Y (f x)).skyscraperSheafFunctor
    (smallEtalePullback f)).hom ≫
      whiskerLeft (sf (point Y (f x))) (componentMate f x) ≫
      whiskerRight (canonicalFibrePullbackIso f x).hom (point X x).skyscraperSheafFunctor ≫
      (Functor.associator (smallEtalePullback f) (sf (point X x))
        (point X x).skyscraperSheafFunctor).hom

/-- The comparison of skyscraper components for one sheaf. -/
def componentBaseChangeMap (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).obj ((component Y (f x)).obj F) ⟶
      (component X x).obj ((smallEtalePullback f).obj F) := (componentBaseChange f x).app F

theorem componentBaseChange_naturality {F H : SmallEtaleAbelianSheaf Y} (a : F ⟶ H) :
    (smallEtalePullback f).map ((component Y (f x)).map a) ≫ componentBaseChangeMap f x H =
      componentBaseChangeMap f x F ≫ (component X x).map ((smallEtalePullback f).map a) :=
  (componentBaseChange f x).naturality a

theorem componentMate_unit (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).map
        (((point Y (f x)).skyscraperSheafAdjunction (A := Ab.{1})).unit.app F) ≫
      (componentMate f x).app ((sf (point Y (f x))).obj F) =
        ((point X x).skyscraperSheafAdjunction (A := Ab.{1})).unit.app
          ((smallEtalePullback f).obj F) ≫
            (point X x).skyscraperSheafFunctor.map ((canonicalFibrePullbackIso f x).inv.app F) := by
  exact unit_mateEquiv ((point Y (f x)).skyscraperSheafAdjunction (A := Ab.{1}))
      ((point X x).skyscraperSheafAdjunction (A := Ab.{1})) (fibreSquare f x) F

theorem componentBaseChange_unit (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).map
        (((point Y (f x)).skyscraperSheafAdjunction (A := Ab.{1})).unit.app F) ≫
      componentBaseChangeMap f x F =
        ((point X x).skyscraperSheafAdjunction (A := Ab.{1})).unit.app
          ((smallEtalePullback f).obj F) := by
  simp only [componentBaseChangeMap, componentBaseChange, component, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id]
  rw [← Category.assoc, componentMate_unit, Category.assoc, ← Functor.map_comp]
  simp only [Iso.inv_hom_id_app]
  change _ ≫ (point X x).skyscraperSheafFunctor.map
    (𝟙 ((sf (point X x)).obj ((smallEtalePullback f).obj F))) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

end WeilConjectures.CurveTrace.Godement



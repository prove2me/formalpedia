-- Prove2me | Definitions.hex_97.hex_61.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmPoint
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGmPoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:08.882036+00:00
-- url     : https://prove2.me/theorems/97617e85-31f3-57c5-8e92-19bfc1f3558f
-- title:
--   Evaluating units of an étale neighbourhood at a geometric point
-- statement:
--   Let $s:\operatorname{Spec}K\to Y$ be a geometric point ($K$ separably closed) and $\mathbb G_m$ the sheaf of units on $Y_{\mathrm{et}}$. `chartGmPointApp V x`: for an étale $V\to Y$ and a lift $x$ of $s$ to $V$, the map $\mathbb G_m(V)\to K^\times$ given by evaluating at $x$; these maps induce `chartGmPointEval`: (stalk of $\mathbb G_m$ at $s$) $\to K^\times$, compatible with germs.
-- source:
--   Auxiliary material of this formalization (étale cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluating units of an étale neighbourhood at a geometric point -/

noncomputable section

open AlgebraicGeometry CategoryTheory FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {K : Type} [Field K] [IsSepClosed K] {Y : Scheme.{0}} (s : Spec (.of K) ⟶ Y)

/-- Evaluation `𝔾_m(V) → K^×` at a lift of the geometric point to `V`. -/
def chartGmPointApp (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Gm Y).obj.obj (op V) ⟶ unitsAb.obj (.of K) :=
  unitsAb.map (x.left.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom)

set_option backward.isDefEq.respectTransparency.types false in

/-- Evaluation of the stalk of `𝔾_m` at a geometric point, `(𝔾_m)_s → K^×`. -/
def chartGmPointEval : (Scheme.pointSmallEtale s).presheafFiber.obj (Gm Y).obj ⟶
    unitsAb.obj (.of K) :=
  (Scheme.pointSmallEtale s).presheafFiberDesc (chartGmPointApp s) (by
    intro U V a x
    let r := a.left.appTop
    let t := x.left.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom
    change unitsAb.map r ≫ unitsAb.map t =
      chartGmPointApp s V ((Scheme.pointSmallEtale s).fiber.map a x)
    have hrt : unitsAb.map (r ≫ t) = unitsAb.map r ≫ unitsAb.map t :=
      unitsAb.map_comp r t
    rw [← hrt]
    apply congrArg unitsAb.map
    change r ≫ t = (x.left ≫ a.left).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom
    rw [Scheme.Hom.comp_appTop, Category.assoc]
    rfl)

@[reassoc]
theorem chartGmPointEval_germ (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x (Gm Y).obj ≫ chartGmPointEval s =
      chartGmPointApp s V x :=
  (Scheme.pointSmallEtale s).toPresheafFiber_presheafFiberDesc _ _ _ _

end WeilConjectures.PoincareDuality.TraceFK



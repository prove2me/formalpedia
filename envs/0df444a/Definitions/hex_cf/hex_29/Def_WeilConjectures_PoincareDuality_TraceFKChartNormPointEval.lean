-- Prove2me | Definitions.hex_cf.hex_29.Def_WeilConjectures_PoincareDuality_TraceFKChartNormPointEval
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormPointEval
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:36.130966+00:00
-- url     : https://prove2.me/theorems/cf290670-0aeb-51fd-b2d3-92dcb034a151
-- title:
--   Evaluation of global functions at a field-valued point
-- statement:
--   For a field $K$ and a point $s:\operatorname{Spec}K\to Y$, `chartPointRingEval s` is the induced ring map $\Gamma(Y,\mathcal O_Y)\to K$, compatible with composition (`chartPointRingEval_comp`) and computed on affine schemes (`chartPointRingEval_Spec`).
-- source:
--   Auxiliary material of this formalization (trace formula), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation of global functions at a field-valued point -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

abbrev chartPointRingEval {K : Type} [Field K] {Y : Scheme.{0}}
    (s : Spec (.of K) ⟶ Y) : Γ(Y, ⊤) ⟶ CommRingCat.of K :=
  s.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom

theorem chartPointRingEval_comp {K : Type} [Field K] {X Y : Scheme.{0}}
    (s : Spec (.of K) ⟶ X) (f : X ⟶ Y) :
    chartPointRingEval (s ≫ f) = f.appTop ≫ chartPointRingEval s := by
  rw [chartPointRingEval, Scheme.Hom.comp_appTop, Category.assoc]

theorem chartPointRingEval_Spec {K : Type} [Field K] {R : CommRingCat.{0}}
    (s : Spec (.of K) ⟶ Spec R) :
    (Scheme.ΓSpecIso R).inv ≫ chartPointRingEval s = Spec.preimage s := by
  let f := Spec.preimage s
  have hs : s = Spec.map f := (Spec.map_preimage s).symm
  calc
    _ = (Scheme.ΓSpecIso R).inv ≫ chartPointRingEval (Spec.map f) := by rw [← hs]
    _ = f := by
      rw [chartPointRingEval, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

theorem chartPointRingEval_toSpec {K : Type} [Field K] {X : Scheme.{0}}
    (s : Spec (.of K) ⟶ X) :
    Spec.preimage (s ≫ X.toSpecΓ) = chartPointRingEval s := by
  rw [← chartPointRingEval_Spec, chartPointRingEval_comp, Scheme.toSpecΓ_appTop,
    Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency.types false in
theorem chartPointRingEval_toGamma {k K : Type} [Field k] [Field K] [IsSepClosed K]
    {Y : Scheme.{0}} (c : Y ⟶ Spec (.of k)) (s : Spec (.of K) ⟶ Y)
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) (a : k) :
    chartPointRingEval x.left (toGamma c V a) = Spec.preimage (s ≫ c) a := by
  let q : Spec (.of K) ⟶ V.left := x.left
  have hq : q ≫ (V.hom ≫ c) = s ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (Over.w x))
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫
      (V.hom ≫ c).appTop ≫ chartPointRingEval q = Spec.preimage (s ≫ c) :=
    (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
      ((chartPointRingEval_comp q (V.hom ≫ c)).symm.trans
        (congrArg chartPointRingEval hq))).trans (chartPointRingEval_Spec (s ≫ c))
  exact congrArg (fun q : CommRingCat.of k ⟶ CommRingCat.of K ↦ q.hom a) h

end WeilConjectures.PoincareDuality.TraceFK



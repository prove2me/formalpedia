-- Prove2me | Definitions.hex_60.hex_7a.Def_WeilConjectures_CurveTrace_PerfectDerivedHomologyNaturality
-- name    : WeilConjectures_CurveTrace_PerfectDerivedHomologyNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:44.709613+00:00
-- url     : https://prove2.me/theorems/607aee9b-00cf-5576-ad21-a3f09f4baef9
-- title:
--   A map in the derived category represented by a map of complexes induces the corresponding map on homology
-- statement:
--   Let $i:A\cong Q(K)$, $j:B\cong Q(L)$ in the derived category of an abelian category, $d:A\to B$ and $f:K\to L$ a map of complexes with $d\,j=i\,Q(f)$. Then, for every $q\in\mathbb Z$, the map $H^q(d)$ corresponds to $H^q(f)$ under the identifications $H^q(A)\cong H^q(K)$ and $H^q(B)\cong H^q(L)$.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A map in the derived category represented by a map of complexes induces the corresponding map on homology -/

noncomputable section
open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {A B : DerivedCategory C} {K L : CochainComplex C ℤ}
  (i : A ≅ DerivedCategory.Q.obj K) (j : B ≅ DerivedCategory.Q.obj L)
  (d : A ⟶ B) (f : K ⟶ L) (hd : d ≫ j.hom = i.hom ≫ DerivedCategory.Q.map f)

include hd in
theorem derivedHomologyMap_comparison (q : ℤ) :
    (DerivedCategory.homologyFunctor C q).map d ≫
        ((DerivedCategory.homologyFunctor C q).mapIso j ≪≫
          (DerivedCategory.homologyFunctorFactors C q).app L).hom =
      ((DerivedCategory.homologyFunctor C q).mapIso i ≪≫
          (DerivedCategory.homologyFunctorFactors C q).app K).hom ≫ homologyMap f q := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, ← Functor.map_comp, hd, Functor.map_comp, Category.assoc]
  have hn := (DerivedCategory.homologyFunctorFactors C q).hom.naturality f
  change (DerivedCategory.homologyFunctor C q).map (DerivedCategory.Q.map f) ≫
      (DerivedCategory.homologyFunctorFactors C q).hom.app L =
    (DerivedCategory.homologyFunctorFactors C q).hom.app K ≫ homologyMap f q at hn
  rw [hn, Category.assoc]

end WeilConjectures.CurveTrace



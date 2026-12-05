-- Prove2me | Definitions.hex_0c.hex_17.Def_WeilConjectures_PoincareDuality_FundSuccLerayModelHeavy
-- name    : WeilConjectures_PoincareDuality_FundSuccLerayModelHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T17:26:09.167747+00:00
-- url     : https://prove2.me/theorems/0c17a33b-cb8e-59d0-900e-5ceb45289bc3
-- title:
--   A Leray model for compactly supported cohomology
-- statement:
--   `lerayModelIso`: compactly supported cohomology of an open of a finite cover $C\to X$ of a proper locally projective $X$, computed on $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_ec.hex_cb.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayProjectiveCompositionNatHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A Leray model for compactly supported cohomology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Additivity WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Compactly supported cohomology computed through a finite cover of a proper scheme. -/
def lerayModelIso {K : Type} [Field K] [IsAlgClosed K] {Xb : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
    [IsProper g] (hproj : LocallyProjective K g) {C : Scheme.{0}} (c : C ⟶ Xb) [IsFinite c]
    {W : Scheme.{0}} (jC : W ⟶ C) [IsOpenImmersion jC] [TopologicalSpace.NoetherianSpace W]
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B)
    (e : W ⟶ D.X) [IsOpenImmersion e] [IsProper D.f]
    {Sb Zs : Scheme.{0}} (gS : Sb ⟶ Spec (.of K)) (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    [IsProper gS] (hprojS : LocallyProjective K gS)
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS]
    (hfac : jC ≫ c ≫ g = e ≫ D.f ≫ eS ≫ jCompl iS ≫ gS)
    {𝒟 : Type*} [Category* 𝒟] (E : 𝒟 ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf W))
    (hE : LC.LerayLevelDiagram E) :
    E ⋙ LC.lerayShriekAb jC (c ≫ g) ≅
      E ⋙ LC.lerayShriekAb e D.f ⋙ LC.lerayShriekAb (eS ≫ jCompl iS) gS :=
  LC.lerayProjectiveCompositionNatIso (𝟙 _) jC (c ≫ g) (eS ≫ jCompl iS) gS e D.f
    (locallyProjective_of_finite K g hproj c) hprojS (locallyProjective_elemFib K D)
    (by simpa only [Category.assoc] using hfac) E hE

end WeilConjectures.PoincareDuality.FundSucc



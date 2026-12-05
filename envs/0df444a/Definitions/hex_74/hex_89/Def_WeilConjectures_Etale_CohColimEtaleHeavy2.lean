-- Prove2me | Definitions.hex_74.hex_89.Def_WeilConjectures_Etale_CohColimEtaleHeavy2
-- name    : WeilConjectures_Etale_CohColimEtaleHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:54.461189+00:00
-- url     : https://prove2.me/theorems/74896727-5b01-50d3-b199-f76d8168559c
-- title:
--   Étale cohomology of a quasi-compact quasi-separated scheme commutes with filtered colimits
-- statement:
--   Let $X$ be a quasi-compact quasi-separated scheme, $D:K\to\mathrm{Sh}(X_{ét},\mathrm{Ab})$ a diagram over a small filtered category $K$, and $q\ge 0$. The canonical map
--   $$\operatorname{colim}_k\operatorname{Ext}^q(\mathbb Z[U],D(k))\to\operatorname{Ext}^q(\mathbb Z[U],\operatorname{colim}_kD(k))$$
--   is bijective
--   - for every quasi-compact quasi-separated étale $X$-scheme $U$ (`bijective_colimit_post_etale`, `bijective_colimit_post_etaleL`);
--   - for $U=X$ (`bijective_colimit_post_top`, `bijective_colimit_post_topL`).
--   The suffix `L` marks the variant with $K$ in universe $u+1$ instead of $u$. This is a heavy companion of the bundle on the final étale object.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 16.1 (tag 0739): cohomology commutes with filtered colimits on a site with a cofinal system of finite coverings, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ac.hex_1d.Thm_WeilConjectures_Etale_CohColim_ExtCommutes_bijective_colimit_post
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale cohomology of a quasi-compact quasi-separated scheme commutes with filtered colimits -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u uK vK

section Zero

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

end Zero

section Etale

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

theorem bijective_colimit_post_etale {K : Type u} [SmallCategory K] [IsFiltered K]
    (U : X.Etale) [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ)
    (D : K ⥤ SmallEtaleAbelianSheaf X) :
    Function.Bijective (colimit.post D
      (extFunctorObj.{u + 1} (freeSheaf (Scheme.smallEtaleTopology X) U) q)) :=
  (extCommutes_etale U q (colimit.isColimit D)).bijective_colimit_post

theorem bijective_colimit_post_etaleL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K]
    (U : X.Etale) [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ)
    (D : K ⥤ SmallEtaleAbelianSheaf X) :
    Function.Bijective (colimit.post D
      (extFunctorObj.{u + 1} (freeSheaf (Scheme.smallEtaleTopology X) U) q)) :=
  (extCommutes_etaleL U q (colimit.isColimit D)).bijective_colimit_post

theorem bijective_colimit_post_top {K : Type u} [SmallCategory K] [IsFiltered K] (q : ℕ)
    (D : K ⥤ SmallEtaleAbelianSheaf X) :
    Function.Bijective (colimit.post D
      (extFunctorObj.{u + 1} (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) q)) :=
  bijective_colimit_post_etale (topEtale X) q D

theorem bijective_colimit_post_topL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K]
    (q : ℕ) (D : K ⥤ SmallEtaleAbelianSheaf X) :
    Function.Bijective (colimit.post D
      (extFunctorObj.{u + 1} (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) q)) :=
  bijective_colimit_post_etaleL (topEtale X) q D

end Etale

end WeilConjectures.Etale.CohColim



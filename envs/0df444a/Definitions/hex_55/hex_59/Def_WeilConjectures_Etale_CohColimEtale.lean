-- Prove2me | Definitions.hex_55.hex_59.Def_WeilConjectures_Etale_CohColimEtale
-- name    : WeilConjectures_Etale_CohColimEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:13:02.022026+00:00
-- url     : https://prove2.me/theorems/5559788f-57c2-5723-93fa-e9058cbc01a1
-- title:
--   Quasi-compactness instances for the final étale object
-- statement:
--   For a scheme $X$ (universe $u$) let $X\xrightarrow{\mathrm{id}}X$ be the final object of the small étale site. If $X$ is quasi-compact, resp. quasi-separated, so is the underlying scheme of this object; both facts are registered as instances. The bundle also records that the comparison isomorphism $\operatorname{Ext}^0(\mathbb Z[U],F)\cong F(U)$ for a free sheaf sends $0$ to $0$ (`extFreeZeroEquiv_zero`), on a site with sheafification and Ext groups.
-- source:
--   Auxiliary instances of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_22.Def_WeilConjectures_Etale_CohColimCech
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Quasi-compactness instances for the final étale object -/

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

lemma extFreeZeroEquiv_zero (U : C) (F : Sheaf J AddCommGrpCat.{u + 1}) :
    extFreeZeroEquiv J U F 0 = 0 :=
  (extFreeZeroAddEquiv J U F).map_zero

end Zero

section Etale

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- The final étale object over a quasi-compact scheme is quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatLeftSchemeDiscretePUnitTopEtale : CompactSpace (topEtale X).left := inferInstanceAs (CompactSpace X)
/-- The final étale object over a quasi-separated scheme is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatLeftSchemeDiscretePUnitTopEtale : QuasiSeparatedSpace (topEtale X).left := inferInstanceAs (QuasiSeparatedSpace X)

end Etale

end WeilConjectures.Etale.CohColim



-- Prove2me | Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
-- name    : WeilConjectures_Etale_CohColimEtaleHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:27.477093+00:00
-- url     : https://prove2.me/theorems/2419918f-f97b-564b-a73c-6898eebde771
-- title:
--   Ext out of a quasi-compact quasi-separated étale object commutes with filtered colimits
-- statement:
--   Let $X$ be a quasi-compact quasi-separated scheme, $U$ an étale $X$-scheme which is quasi-compact and quasi-separated, and $c$ a colimit cocone of a diagram $D$ of abelian sheaves on $X_{ét}$ indexed by a small filtered category. Then for every $q$, $\operatorname{Ext}^q(\mathbb Z[U],-)$ commutes with $c$ in the elementwise sense of `ExtCommutes`:
--   - `extCommutes_etale` (index category in universe $u$) and `extCommutes_etaleL` (universe $u+1$);
--   - `extCommutes_topL`, the case $U=X$ (the final object), index category in universe $u+1$.
--
--   Since $\operatorname{Ext}^q(\mathbb Z[U],F)=H^q(U,F)$, this is the statement that étale cohomology of a quasi-compact quasi-separated scheme commutes with filtered colimits of abelian sheaves. This is a heavy companion of the bundle on the final étale object.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 16.1 (tag 0739): cohomology commutes with filtered colimits on a site with a cofinal system of finite coverings, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_29.hex_f8.Thm_WeilConjectures_Etale_CohColim_extCommutes_zero_of_secColim
import Definitions.hex_35.hex_6c.Def_WeilConjectures_Etale_CohColimCechHeavy2
import Definitions.hex_8b.hex_e0.Def_WeilConjectures_Etale_ExtFilteredColimitsHeavy
import Definitions.hex_55.hex_59.Def_WeilConjectures_Etale_CohColimEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext out of a quasi-compact quasi-separated étale object commutes with filtered colimits -/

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

theorem extCommutes_etale {K : Type u} [SmallCategory K] [IsFiltered K] (U : X.Etale)
    [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ)
    {D : K ⥤ SmallEtaleAbelianSheaf X} {c : Cocone D} (hc : IsColimit c) :
    ExtCommutes (freeSheaf (Scheme.smallEtaleTopology X) U) D c q :=
  extCommutes (freeSheaf (Scheme.smallEtaleTopology X) U)
    (fun D' ↦ extCommutes_zero_of_secColim
      (secColim_qcqs (colimit.isColimit D') ⟨‹_›, ‹_›⟩))
    (fun I hI q ↦ ext_colimit_injective_subsingleton (colimit.isColimit I) hI ⟨‹_›, ‹_›⟩ q) q hc

theorem extCommutes_etaleL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K] (U : X.Etale)
    [CompactSpace U.left] [QuasiSeparatedSpace U.left] (q : ℕ)
    {D : K ⥤ SmallEtaleAbelianSheaf X} {c : Cocone D} (hc : IsColimit c) :
    ExtCommutes (freeSheaf (Scheme.smallEtaleTopology X) U) D c q :=
  extCommutes (freeSheaf (Scheme.smallEtaleTopology X) U)
    (fun D' ↦ extCommutes_zero_of_secColim
      (secColim_qcqsL (colimit.isColimit D') ⟨‹_›, ‹_›⟩))
    (fun I hI q ↦ ext_colimit_injective_subsingletonL (colimit.isColimit I) hI ⟨‹_›, ‹_›⟩ q) q hc

theorem extCommutes_topL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K] (q : ℕ)
    {D : K ⥤ SmallEtaleAbelianSheaf X} {c : Cocone D} (hc : IsColimit c) :
    ExtCommutes (freeSheaf (Scheme.smallEtaleTopology X) (topEtale X)) D c q :=
  extCommutes_etaleL (topEtale X) q hc

end Etale

end WeilConjectures.Etale.CohColim



-- Prove2me | Definitions.hex_35.hex_6c.Def_WeilConjectures_Etale_CohColimCechHeavy2
-- name    : WeilConjectures_Etale_CohColimCechHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:12.264047+00:00
-- url     : https://prove2.me/theorems/356c860c-409c-5cb8-be30-ddf85d0c374b
-- title:
--   Ext from a free sheaf into a filtered colimit of injective étale sheaves vanishes in positive degree
-- statement:
--   Let $X$ be a quasi-compact quasi-separated scheme, $D$ a filtered diagram of injective abelian sheaves on $X_{ét}$ with cocone $c$, and $U$ a quasi-compact quasi-separated étale $X$-scheme. Then $\operatorname{Ext}^{q+1}(\mathbb Z[U],c.\mathrm{pt})=0$ for all $q$, where $\mathbb Z[U]$ is the free abelian sheaf on $U$:
--   - `ext_colimit_subsingleton_of_secColim`, assuming that sections over quasi-compact quasi-separated étale objects commute with $c$;
--   - `ext_colimit_injective_subsingleton` and `ext_colimit_injective_subsingletonL`, for a colimit cocone of a diagram indexed by a small filtered category in universe $u$, resp. $u+1$.
--
--   The argument is Cartan's criterion: Čech acyclicity on a cofinal system of coverings whose fibre products stay in the system implies the vanishing of cohomology. This is a heavy companion of the bundle on sections of filtered colimits.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 10.9 (tag 03F9): vanishing of higher Čech cohomology on a cofinal system of coverings implies vanishing of cohomology, p. 16. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8f.hex_88.Def_WeilConjectures_Etale_CechInjectiveAcyclicHeavy
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_Etale_CohColimCechHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext from a free sheaf into a filtered colimit of injective étale sheaves vanishes in positive degree -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u uK vK

open Cech

section Cech

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

end Cech

section Etale

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

theorem ext_colimit_subsingleton_of_secColim {K : Type uK} [Category.{vK} K] [IsFiltered K]
    [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
    {D : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}} {c : Cocone D}
    (hsec : ∀ {N : X.Etale}, qcqsProp X N → SecColim c N) (hD : ∀ k, Injective (D.obj k))
    {U : X.Etale} (hU : qcqsProp X U) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) U) c.pt (q + 1)) :=
  cartan (cartanDataQcqs X) (cechAcyclicFor_colimit hsec hD) hU q

theorem ext_colimit_injective_subsingleton {K : Type u} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ k, Injective (D.obj k))
    {U : X.Etale} (hU : qcqsProp X U) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) U) c.pt (q + 1)) :=
  ext_colimit_subsingleton_of_secColim (fun hN ↦ secColim_qcqs hc hN) hD hU q

theorem ext_colimit_injective_subsingletonL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}} {c : Cocone D}
    (hc : IsColimit c) (hD : ∀ k, Injective (D.obj k))
    {U : X.Etale} (hU : qcqsProp X U) (q : ℕ) :
    Subsingleton (Ext (freeSheaf (Scheme.smallEtaleTopology X) U) c.pt (q + 1)) :=
  ext_colimit_subsingleton_of_secColim (fun hN ↦ secColim_qcqsL hc hN) hD hU q

end Etale

end WeilConjectures.Etale.CohColim



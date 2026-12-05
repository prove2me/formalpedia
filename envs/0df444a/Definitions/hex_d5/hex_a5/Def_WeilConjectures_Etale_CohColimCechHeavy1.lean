-- Prove2me | Definitions.hex_d5.hex_a5.Def_WeilConjectures_Etale_CohColimCechHeavy1
-- name    : WeilConjectures_Etale_CohColimCechHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:14:11.591588+00:00
-- url     : https://prove2.me/theorems/d5a59285-4dd5-5267-a328-25bbbd06cefd
-- title:
--   A filtered colimit of injective étale sheaves is Čech-acyclic on quasi-compact quasi-separated coverings
-- statement:
--   Let $X$ be a quasi-compact quasi-separated scheme and $c$ a cocone on a filtered diagram $D:K\to\mathrm{Sh}(X_{ét},\mathrm{Ab})$, where the forgetful functor of abelian groups preserves colimits of shape $K$. Assume that sections over every quasi-compact quasi-separated étale $X$-scheme commute with $c$ (`SecColim`) and that every $D(k)$ is an injective sheaf. Then the vertex $c.\mathrm{pt}$ is Čech-acyclic for the Cartan data of quasi-compact quasi-separated objects and their finite coverings (`cechAcyclicFor_colimit`).
--
--   This is a heavy companion of the bundle on sections of filtered colimits: it holds this acyclicity statement, which that bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 16.1 (tag 0739): cohomology commutes with filtered colimits on a site with a cofinal system of finite coverings, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_7b.hex_1b.Thm_WeilConjectures_Etale_CohColim_cechAcyclic_colimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A filtered colimit of injective étale sheaves is Čech-acyclic on quasi-compact quasi-separated coverings -/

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

theorem cechAcyclicFor_colimit {K : Type uK} [Category.{vK} K] [IsFiltered K]
    [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
    {D : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}} {c : Cocone D}
    (hsec : ∀ {N : X.Etale}, qcqsProp X N → SecColim c N) (hD : ∀ k, Injective (D.obj k)) :
    CechAcyclicFor (cartanDataQcqs X) c.pt := by
  intro U hU 𝒰 h𝒰
  have := h𝒰.2.1
  exact cechAcyclic_colimit 𝒰 (fun σ ↦ hsec (qcqs_widePullback _ _ _ hU fun k ↦ h𝒰.2.2 (σ k)))
    fun k ↦ have := hD k; cechAcyclic_of_injective 𝒰 (D.obj k)

end Etale

end WeilConjectures.Etale.CohColim



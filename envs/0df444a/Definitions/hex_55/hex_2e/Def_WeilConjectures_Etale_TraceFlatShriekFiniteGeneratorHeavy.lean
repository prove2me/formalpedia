-- Prove2me | Definitions.hex_55.hex_2e.Def_WeilConjectures_Etale_TraceFlatShriekFiniteGeneratorHeavy
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteGeneratorHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:54.458412+00:00
-- url     : https://prove2.me/theorems/552ebdd1-157b-50c5-9b30-b49240a3dad0
-- title:
--   Stalk generators of $j_!$ under pullback
-- statement:
--   For $j=a\circ f$ étale and a geometric point $u$ of $V$ with separably closed field, the stalk generator of $j_!G$ at $j\circ u$, read through the stalk isomorphism of $j^{*}$, is the stalk at $u$ of the unit $G\to j^{*}j_!G$ (private lemma). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bf.hex_91.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMap
import Definitions.hex_bf.hex_55.Def_WeilConjectures_Etale_TraceFlatShriekStalkRestrPullback
import Theorems.hex_72.hex_84.Thm_WeilConjectures_Etale_TraceFlat_etaleRestrPresheafStalk_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalk generators of $j_!$ under pullback -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsSepClosed K] (u : Spec (.of K) ⟶ V)

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriekStalkGenerator_pullback (G : SmallEtaleAbelianSheaf V) :
    shriekStalkGenerator (a ≫ f) (u ≫ (a ≫ f)) ⟨u, rfl⟩ G ≫
      (sheafFiberPullbackIso (a ≫ f) u).hom.app ((shriek (a ≫ f)).obj G) =
    (Scheme.pointSmallEtale u).sheafFiber.map
      (((shriekAdj (a ≫ f)).ofNatIsoRight (restrIsoPullback (a ≫ f))).unit.app G) := by
  let j := a ≫ f
  let H := (shriek j).obj G
  let η := (shriekAdj j).unit.app G
  let ψ := Scheme.pointSmallEtale u
  let ρ := (restrIsoPullback j).hom.app H
  let κ := (sheafFiberPullbackIso j u).hom.app H
  change (ψ.sheafFiber.map η ≫ etaleRestrPresheafStalk j (u ≫ j) ⟨u, rfl⟩ H.obj) ≫ κ =
    ψ.sheafFiber.map (η ≫ ρ)
  calc
    _ = ψ.sheafFiber.map η ≫ (etaleRestrPresheafStalk j (u ≫ j) ⟨u, rfl⟩ H.obj ≫ κ) :=
      Category.assoc _ _ _
    _ = ψ.sheafFiber.map η ≫ ψ.sheafFiber.map ρ :=
      congrArg (fun k ↦ ψ.sheafFiber.map η ≫ k) (WeilConjectures.Etale.TraceFlat.etaleRestrPresheafStalk_pullback j u H)
    _ = _ := (ψ.sheafFiber.map_comp η ρ).symm

end WeilConjectures.Etale.TraceFlat



-- Prove2me | Definitions.hex_05.hex_5d.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPushforward
-- name    : WeilConjectures_Etale_TraceFlatSupportRestrictionPushforward
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:22.674253+00:00
-- url     : https://prove2.me/theorems/055dbc10-2b86-56b3-b977-26f0b78ec4c6
-- title:
--   The restriction-pushforward isomorphism is the base change map
-- statement:
--   For a cartesian square of étale maps, the isomorphism $j^{*}i_*\cong u_*j'^{*}$ is the base change map up to identifying restriction with pullback (`restrCartesianPushforward_eq_bcMap`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_90.hex_ff.Def_WeilConjectures_CurveTrace_ShriekCartesianPaste
import Definitions.hex_63.hex_65.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionSite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The restriction-pushforward isomorphism is the base change map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.CurveTrace.ParallelComponents.Pasting

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

private theorem restr_unit_app {A B : Scheme.{0}} (q : A ⟶ B) [Etale q]
    (F : SmallEtaleAbelianSheaf B) (V : B.Etale) :
    ((restrAdj q).unit.app F).hom.app (op V) =
      F.obj.map ((etaleMapAdj q).counit.app V).op := rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem restrCartesian_transpose (G : SmallEtaleAbelianSheaf P') :
    (PF i).map ((restrAdj j').unit.app G) ≫ (bcTheta h.flip).app ((restr j').obj G) =
      (restrAdj j).unit.app ((PF i).obj G) ≫
        (PF j).map ((restrCartesianPushforwardIso j i u j' h).hom.app G) := by
  ext V : 3
  obtain ⟨V⟩ := V
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, push_map_app,
    bcTheta_app, restr_unit_app, restrCart_hom_app]
  have e := congrArg (fun k ↦ G.obj.map k.op) (restrCartesianSite_counit j i u j' h V)
  simp only [op_comp, Functor.map_comp] at e
  exact e

set_option backward.isDefEq.respectTransparency.types false in

theorem restrCartesianPushforward_eq_bcMap (G : SmallEtaleAbelianSheaf P') :
    (restrCartesianPushforwardIso j i u j' h).hom.app G ≫
      (PF u).map ((restrIsoPullback j').hom.app G) =
    (restrIsoPullback j).hom.app ((PF i).obj G) ≫ (bcMap h.flip).app G := by
  let R := (restrCartesianPushforwardIso j i u j' h).hom.app G
  let r := (restrIsoPullback j).hom.app ((PF i).obj G)
  let r' := (restrIsoPullback j').hom.app G
  let b := (bcMap h.flip).app G
  let η := (restrAdj j).unit.app ((PF i).obj G)
  let η' := (restrAdj j').unit.app G
  let θ := bcTheta h.flip
  have hR : (PF i).map η' ≫ θ.app ((restr j').obj G) = η ≫ (PF j).map R :=
    restrCartesian_transpose j i u j' h G
  have hj : η ≫ (PF j).map r = (adj j).unit.app ((PF i).obj G) :=
    Adjunction.unit_leftAdjointUniq_hom_app (restrAdj j) (adj j) _
  have hj' : η' ≫ (PF j').map r' = (adj j').unit.app G :=
    Adjunction.unit_leftAdjointUniq_hom_app (restrAdj j') (adj j') _
  have hθ : (PF i).map ((PF j').map r') ≫ θ.app ((PB j').obj G) =
      θ.app ((restr j').obj G) ≫ (PF j).map ((PF u).map r') := θ.naturality r'
  change R ≫ (PF u).map r' = r ≫ b
  apply ((restrAdj j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change η ≫ (PF j).map (R ≫ (PF u).map r') = η ≫ (PF j).map (r ≫ b)
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc η, ← Category.assoc η,
    ← hR, hj, Category.assoc, ← hθ, ← Functor.map_comp_assoc, hj']
  exact bcMap_transpose h.flip G

end WeilConjectures.Etale.TraceFlat



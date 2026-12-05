-- Prove2me | Definitions.hex_e5.hex_ba.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
-- name    : WeilConjectures_Etale_TraceFlatSupportRestrictionPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:00:03.706376+00:00
-- url     : https://prove2.me/theorems/e5baad7a-bd6b-553d-a35d-755d0effc60e
-- title:
--   The restriction mate is the pullback square isomorphism
-- statement:
--   For a cartesian square of étale maps, the mate $u^{*}j^{*}\to j'^{*}i^{*}$ followed by the identification of restriction with pullback is the square isomorphism of pullbacks (`restrCartesianMate_eq_sqPullIso`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_5d.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionPushforward
import Definitions.hex_41.hex_01.Def_WeilConjectures_Etale_TraceFlatSupportRestrictionUnits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The restriction mate is the pullback square isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
open WeilConjectures.TraceFormula.Additivity (sqPullIso unitI)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

variable {U P U' P' : Scheme.{0}} (j : U ⟶ P) [Etale j]
  (i : P' ⟶ P) (u : U' ⟶ U) (j' : U' ⟶ P') [Etale j']
  (h : IsPullback u j' j i)

private theorem compose_unit_comparisons {D E : Type*} [Category* D] [Category* E]
    {L : E ⥤ D} {R : D ⥤ E} (a₀ : L ⊣ R) {B B' : D} {x y M M' : E}
    {b : L.obj x ⟶ B} {q : B ⟶ B'} {p : x ⟶ y} {c : L.obj y ⟶ B'}
    {l : x ⟶ M} {r : M ⟶ M'} {l' : y ⟶ M'} {e : M ⟶ R.obj B} {θ : M' ⟶ R.obj B'}
    (hB : l ≫ e = a₀.unit.app x ≫ R.map b) (hR : e ≫ R.map q = r ≫ θ)
    (hr : l ≫ r = p ≫ l') (hc : l' ≫ θ = a₀.unit.app y ≫ R.map c) :
    b ≫ q = L.map p ≫ c := by
  apply (a₀.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, R.map_comp, R.map_comp,
    ← Category.assoc, ← hB, Category.assoc, hR, ← Category.assoc, hr, Category.assoc, hc,
    ← Category.assoc, ← a₀.unit_naturality, Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

theorem restrCartesianMate_eq_sqPullIso (G : SmallEtaleAbelianSheaf P) :
    (restrCartesianMate j i u j' h).app G ≫ (restrIsoPullback j').hom.app ((PB i).obj G) =
      (PB u).map ((restrIsoPullback j).hom.app G) ≫ (sqPullIso j i j' u h.w.symm).hom.app G := by
  let r := (restrIsoPullback j).hom
  let r' := (restrIsoPullback j').hom
  let b := (restrCartesianMate j i u j' h).app G
  let R := (restrCartesianPushforwardIso j i u j' h).hom.app ((PB i).obj G)
  let B := (PB i).obj G
  let c := (sqPullIso j i j' u h.w.symm).hom.app G
  let η : G ⟶ (PF i).obj B := unitI i G
  have hB : (restr j).map η ≫ R =
      (adj u).unit.app ((restr j).obj G) ≫ (PF u).map b :=
    restrCartesianMate_unit j i u j' h G
  have hR : R ≫ (PF u).map (r'.app B) = r.app ((PF i).obj B) ≫ (bcMap h.flip).app B :=
    restrCartesianPushforward_eq_bcMap j i u j' h B
  have hr : (restr j).map η ≫ r.app ((PF i).obj B) = r.app G ≫ (PB j).map η :=
    r.naturality η
  have hc : (PB j).map η ≫ (bcMap h.flip).app B =
      (adj u).unit.app ((PB j).obj G) ≫ (PF u).map c :=
    pullback_unit_bcMap_flip j i u j' h G
  exact compose_unit_comparisons (adj u) hB hR hr hc

end WeilConjectures.Etale.TraceFlat



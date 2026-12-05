-- Prove2me | Definitions.hex_c9.hex_72.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionTerminal
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionTerminal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:54.844191+00:00
-- url     : https://prove2.me/theorems/c972be93-c876-5038-b8d4-229410a64593
-- title:
--   Free sheaves on terminal objects under base change
-- statement:
--   The free sheaf on the terminal object is compatible with base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_d9.Def_WeilConjectures_HigherDirectImage_CurveMVPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Free sheaves on terminal objects under base change -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal pfi_inv_naturality)

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem map_comp_to_terminal {C D : Type*} [Category C] [Category D]
    (A : C ⥤ D) {U V W V' T : C} (hT : IsTerminal T)
    (a : U ⟶ V) (b : V ⟶ W) (c : W ⟶ T) (d : U ⟶ V') (e : V' ⟶ T)
    {Q : D} (r : A.obj T ⟶ Q) :
    A.map a ≫ A.map b ≫ A.map c ≫ r = A.map d ≫ A.map e ≫ r := by
  simp only [← Functor.map_comp_assoc]
  rw [hT.hom_ext (a ≫ b ≫ c) (d ≫ e)]

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)

set_option backward.isDefEq.respectTransparency.types false in
theorem bcFree_terminal :
    (freeSheafFunctor (smallEtaleSiteTopology Y')).map ((smallEtaleBaseChange f').map (tZ g)) ≫
      bcFree h (topEtale X) ≫
      (smallEtalePullback g').map ((freeSheafFunctor (smallEtaleSiteTopology Y)).map (inv (tZ f))) =
    (freeSheafFunctor (smallEtaleSiteTopology Y')).map (inv (tZ f')) ≫ tau g' := by
  rw [bcFree, tau, Category.assoc, pfi_inv_naturality g' (inv (tZ f))]
  simp only [Category.assoc]
  exact map_comp_to_terminal (freeSheafFunctor (smallEtaleSiteTopology Y'))
    (bcTopIsTerminal g') ((smallEtaleBaseChange f').map (tZ g)) ((bcTau h).app (topEtale X))
    ((smallEtaleBaseChange g').map (inv (tZ f))) (inv (tZ f')) (tZ g')
    (pullbackFreeIso g' (topEtale Y)).inv

end WeilConjectures.PoincareDuality.TraceFK



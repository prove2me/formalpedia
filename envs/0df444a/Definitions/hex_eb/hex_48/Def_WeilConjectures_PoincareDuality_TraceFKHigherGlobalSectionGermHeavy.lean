-- Prove2me | Definitions.hex_eb.hex_48.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGermHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:28.422709+00:00
-- url     : https://prove2.me/theorems/eb48e06f-d750-5652-9c42-f675bd114dfb
-- title:
--   Germs of global classes under base change, heavy part
-- statement:
--   The base change compatibility of global classes, at the level of germs.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a5.hex_3a.Thm_WeilConjectures_PoincareDuality_TraceFK_higherGlobalSection_baseChange
import Definitions.hex_e6.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionGerm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Germs of global classes under base change, heavy part -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Sp (tP)


namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem higherGlobalSection_germ_baseChange {X Y X' Y' : Scheme.{0}}
    {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X') (q : ℕ)
    {F : SmallEtaleAbelianSheaf Y}
    (x : Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) F q) :
    let R := (higherDirectImage f q).obj F
    let R' := (higherDirectImage f' q).obj ((smallEtalePullback g').obj F)
    let Φ := Scheme.pointSmallEtale p
    Φ.sheafFiber.map (higherDirectImageBaseChange h q F)
      ((sheafFiberPullbackIso g p).hom.app R
        ((Scheme.pointSmallEtale (p ≫ g)).toPresheafFiber (topEtale X) (tP (p ≫ g)) R.obj
          (higherGlobalSection f q x))) =
    Φ.toPresheafFiber (topEtale X') (tP p) R'.obj (higherGlobalSection f' q (res g' F q x)) := by
  dsimp only
  rw [higherDirectImage_globalGerm h p q F, WeilConjectures.PoincareDuality.TraceFK.higherGlobalSection_baseChange h q x]

end WeilConjectures.PoincareDuality.TraceFK



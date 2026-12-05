-- Prove2me | Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:27.679741+00:00
-- url     : https://prove2.me/theorems/6a20966e-77c3-5c3d-9e5e-df5f8ecda672
-- title:
--   The Kummer class on fibres: heavy part
-- statement:
--   The restriction of the Kummer class of $\mathbb P^1_A$ to the fibre over a field.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_c2.hex_03.Thm_WeilConjectures_PoincareDuality_TraceFK_lineTransitionUnit_val
import Definitions.hex_1e.hex_60.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer class on fibres: heavy part -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve


namespace WeilConjectures.PoincareDuality.TraceFK

variable {A : Type} [CommRing A] {L : Type} [Field L] [IsAlgClosed L]

set_option backward.isDefEq.respectTransparency.types false in
private theorem line_unit_after_pullback {Y : Scheme.{0}} (g : Y ⟶ P1 A)
    (h : IsUnit ((mvInterToV (g ⁻¹ᵁ opU A) (g ⁻¹ᵁ opV A)).appTop
      ((g ∣_ opV A).appTop ((opV A).topIso.inv (ψV A Polynomial.X))))) :
    Units.map (mvInterMap g (opU A) (opV A)).appTop.hom.toMonoidHom (lineTransitionUnit A) =
      mvUnit (g ⁻¹ᵁ opU A) (g ⁻¹ᵁ opV A)
        ((g ∣_ opV A).appTop ((opV A).topIso.inv (ψV A Polynomial.X))) h := by
  apply Units.ext
  change (mvInterMap g (opU A) (opV A)).appTop ((lineTransitionUnit A).val) = _
  rw [WeilConjectures.PoincareDuality.TraceFK.lineTransitionUnit_val]
  have htop := congrArg Scheme.Hom.appTop (mvInterMap_toV g (opU A) (opV A))
  simp only [Scheme.Hom.comp_appTop] at htop
  exact congrArg
    (fun m ↦ CommRingCat.Hom.hom m ((opV A).topIso.inv (ψV A Polynomial.X))) htop

end WeilConjectures.PoincareDuality.TraceFK



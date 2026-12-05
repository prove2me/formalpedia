-- Prove2me | Definitions.hex_f2.hex_d3.Def_WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteSupportHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:56.566403+00:00
-- url     : https://prove2.me/theorems/f2d3a059-c64a-5496-8200-7a473c96df3b
-- title:
--   An explicit formula for the section-supported unit
-- statement:
--   The section-supported unit $a^{*}G\to p_*b^{*}G$ is the composite of $p_*d_*\cong\mathrm{id}$, $a^{*}\cong d^{*}b^{*}$, $d_*\cong d_!$ and the counit of $d_!\dashv d^{*}$ (`sectionSupportedUnit_app`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # An explicit formula for the section-supported unit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)

set_option backward.isDefEq.respectTransparency.types false in

lemma sectionSupportedUnit_app (G : SmallEtaleAbelianSheaf C) :
    (sectionSupportedUnit d p b a hd ha).app G =
      (sectionPushIso d p hd).inv.app ((smallEtalePullback a).obj G) ≫
        (smallEtalePushforward p).map
          ((smallEtalePushforward d).map ((sectionRestrIso d b a ha).hom.app G) ≫
            (ShriekFin.clopenIso d).inv.app ((restr d).obj ((smallEtalePullback b).obj G)) ≫
            (shriekAdj d).counit.app ((smallEtalePullback b).obj G)) := by
  simp only [sectionSupportedUnit, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.isoWhiskerRight_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj, Category.id_comp, Category.comp_id]

end WeilConjectures.Etale.TraceFlat



-- Prove2me | Definitions.hex_38.hex_74.Def_WeilConjectures_Etale_StalkBaseChangeHeavy1
-- name    : WeilConjectures_Etale_StalkBaseChangeHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:13:07.863369+00:00
-- url     : https://prove2.me/theorems/3874acfb-292a-5f82-aaad-9fdaa0c0c326
-- title:
--   Composing pullbacks of Ext classes
-- statement:
--   Pulling back an Ext class along $b$ then $a$ equals pulling it back along $a\circ b$, up to the canonical comparison isomorphisms (`pbExt_pbExt`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_88.hex_22.Thm_WeilConjectures_Etale_CohPb_pbExt_comp
import Definitions.hex_3d.hex_45.Def_WeilConjectures_Etale_StalkBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composing pullbacks of Ext classes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim CohPb

lemma pbExt_pbExt {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (q : ℕ)
    (G : SmallEtaleAbelianSheaf C) (W : C.Etale) x :
    pbExt a q _ _ (pbExt b q G W x) =
      (Ext.mk₀ ((freeSheafFunctor _).map ((bcComp a b).inv.app W))).comp
        ((pbExt (a ≫ b) q G W x).comp (Ext.mk₀ ((smallEtalePullbackComp a b).hom.app G))
          (add_zero q)) (zero_add q) := by
  rw [WeilConjectures.Etale.CohPb.pbExt_comp, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    ← (freeSheafFunctor (smallEtaleSiteTopology A)).map_comp, Iso.inv_hom_id_app,
    (freeSheafFunctor (smallEtaleSiteTopology A)).map_id, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app]
  exact (Ext.comp_mk₀_id _).symm

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

end WeilConjectures.Etale.ShStalk



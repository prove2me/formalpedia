-- Prove2me | Definitions.hex_94.hex_ab.Def_WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
-- name    : WeilConjectures_HigherDirectImage_CurveResFiniteHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:40:15.302521+00:00
-- url     : https://prove2.me/theorems/94ab767b-e0ab-5358-abc5-392f5fd8d318
-- title:
--   Restriction along a composite
-- statement:
--   $\mathrm{res}_{a\circ b}=\mathrm{res}_b\circ\mathrm{res}_a$ (up to the canonical isomorphism $(a\circ b)^*\cong b^*a^*$).
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.Etale.CohPb.pbExt_comp` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_88.hex_22.Thm_WeilConjectures_Etale_CohPb_pbExt_comp
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Restriction along a composite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.CohPb WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}}

theorem res_comp (a : Z ⟶ Y) (b : Y ⟶ X) (F : SmallEtaleAbelianSheaf X) (q : ℕ)
    (x : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F q) :
    res a ((smallEtalePullback b).obj F) q (res b F q x) =
      (res (a ≫ b) F q x).comp (Ext.mk₀ ((smallEtalePullbackComp a b).hom.app F)) (add_zero q) := by
  rw [res_eq_pbExt, res_eq_pbExt, res_eq_pbExt, pbExt_naturality, WeilConjectures.Etale.CohPb.pbExt_comp]
  have ht : tZ a ≫ (smallEtaleBaseChange a).map (tZ b) =
      tZ (a ≫ b) ≫ (bcComp a b).hom.app (topEtale X) := (isTerminal_bc_bc a b).hom_ext _ _
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, ht,
    Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    show (smallEtalePullbackComp a b).inv.app F ≫ (smallEtalePullbackComp a b).hom.app F =
      𝟙 ((smallEtalePullback a).obj ((smallEtalePullback b).obj F)) from
      (smallEtalePullbackComp a b).inv_hom_id_app F, Ext.comp_mk₀_id]

end WeilConjectures.HigherDirectImage.Res



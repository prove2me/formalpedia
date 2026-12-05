-- Prove2me | Definitions.hex_dd.hex_6f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionMate
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorTransitionMate
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:12.163836+00:00
-- url     : https://prove2.me/theorems/dd6f0f8b-61ac-5873-a1c5-c4bc8ccb5d4f
-- title:
--   Transitions of generator sheaves under adjunction
-- statement:
--   The transition of generator sheaves corresponds, under $a_!\dashv a^*$, to restriction of sections.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transitions of generator sheaves under adjunction -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem shriekComp_mate {W V U : Scheme.{0}}
    (b : W ⟶ V) [Etale b] (a : V ⟶ U) [Etale a]
    {B : SmallEtaleAbelianSheaf W} {F : SmallEtaleAbelianSheaf U}
    (m : (shriek a).obj ((shriek b).obj B) ⟶ F) :
    (shriekAdj (b ≫ a)).homEquiv _ _ ((shriekCompIso b a).hom.app B ≫ m) =
      (shriekAdj b).homEquiv _ _ ((shriekAdj a).homEquiv _ _ m) ≫
        (restrCompIso b a).inv.app F := by
  let H := shriekAdj (b ≫ a)
  let J := (shriekAdj b).comp (shriekAdj a)
  let R := restrCompIso b a
  let J' := J.ofNatIsoRight R.symm
  change H.homEquiv _ _ ((H.leftAdjointUniq J').hom.app B ≫ m) = _
  calc
    _ = H.homEquiv _ _ ((H.leftAdjointUniq J').hom.app B) ≫ (restr (b ≫ a)).map m :=
      H.homEquiv_naturality_right _ _
    _ = J'.homEquiv _ _ m := by
      rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    _ = _ := by
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
      rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem etaleAug_mate {W V : Scheme.{0}} (b : W ⟶ V) [Etale b]
    (A : Ab.{1}) :
    (shriekAdj b).homEquiv _ _ (etaleAug b A) =
      (((restrIsoPullback b).app (const V A)) ≪≫ constIso b A).inv := by
  apply (Equiv.apply_eq_iff_eq_symm_apply _).2
  rw [Adjunction.homEquiv_counit]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem genTransition_mate {W V U : Scheme.{0}} (a : V ⟶ U) [Etale a]
    (b : W ⟶ V) [Etale b] (A : Ab.{1}) {F : SmallEtaleAbelianSheaf U}
    (t : (shriek a).obj (const V A) ⟶ F) :
    (shriekAdj (b ≫ a)).homEquiv _ _ (genTransition a b A ≫ t) =
      (((restrIsoPullback b).app (const V A)) ≪≫ constIso b A).inv ≫
        (restr b).map ((shriekAdj a).homEquiv _ _ t) ≫ (restrCompIso b a).inv.app F := by
  unfold genTransition
  rw [Category.assoc, shriekComp_mate, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, etaleAug_mate, Category.assoc]

end WeilConjectures.PoincareDuality.TraceFK



-- Prove2me | Definitions.hex_b5.hex_1d.Def_WeilConjectures_CurveTrace_TraceCurveBaseChangeMate
-- name    : WeilConjectures_CurveTrace_TraceCurveBaseChangeMate
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:18.373919+00:00
-- url     : https://prove2.me/theorems/b51dc8b4-77a9-5ead-9856-0797540679b9
-- title:
--   The base change map as a mate
-- statement:
--   For a cartesian square $g'\colon Y'\to Y$, $f'\colon Y'\to X'$ over $f$, $g$: the base change map $g^{*}f_*\to f'_*g'^{*}$ agrees with the mate of the square isomorphism, through the counits and units.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The base change map as a mate -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.HigherDirectImage.Res
open WeilConjectures.TraceFormula.Additivity
namespace WeilConjectures.CurveTrace.Trace.Curve.FinalMate

lemma pullbackCongr_inv_app {A B : Scheme.{0}} {f g : A ⟶ B} (e : f = g)
    (F : SmallEtaleAbelianSheaf B) :
    (pullbackCongr e).inv.app F =
      eqToHom (congrArg (fun q => (smallEtalePullback q).obj F) e.symm) := by
  cases e
  rfl

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
  {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g)

theorem bcMap_counit_eq_sq (G : SmallEtaleAbelianSheaf Y) :
    (sqPullIso f g f' g' h.w.symm).inv.app ((smallEtalePushforward f).obj G) ≫
      (smallEtalePullback g').map ((smallEtalePullbackPushforwardAdjunction f).counit.app G) =
    (smallEtalePullback f').map ((bcMap h).app G) ≫
      (smallEtalePullbackPushforwardAdjunction f').counit.app
        ((smallEtalePullback g').obj G) := by
  simp only [sqPullIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    pullbackCongr_inv_app, Category.assoc]
  rw [bc_counit h G, Iso.inv_hom_id_app_assoc]

theorem bcMap_eq_baseChangeSq (G : SmallEtaleAbelianSheaf Y) :
    (bcMap h).app G = (baseChangeSq f g f' g' h.w.symm).app G := by
  let adj := smallEtalePullbackPushforwardAdjunction f'
  let a := (sqPullIso f g f' g' h.w.symm).inv.app ((smallEtalePushforward f).obj G) ≫
    (smallEtalePullback g').map ((smallEtalePullbackPushforwardAdjunction f).counit.app G)
  have hc := bcMap_counit_eq_sq h G
  change a = (smallEtalePullback f').map ((bcMap h).app G) ≫ adj.counit.app _ at hc
  calc
    (bcMap h).app G = adj.homEquiv _ _ ((adj.homEquiv _ _).symm ((bcMap h).app G)) :=
      ((adj.homEquiv _ _).apply_symm_apply _).symm
    _ = adj.homEquiv _ _ a := by rw [Adjunction.homEquiv_counit, ← hc]; rfl
    _ = (baseChangeSq f g f' g' h.w.symm).app G := by
      simp only [Adjunction.homEquiv_unit, baseChangeSq_app]
      rfl

theorem pullback_unit_bcMap (F : SmallEtaleAbelianSheaf X) :
    (smallEtalePullback g).map (unitI f F) ≫
        (bcMap h).app ((smallEtalePullback f).obj F) =
      (smallEtalePullbackPushforwardAdjunction f').unit.app ((smallEtalePullback g).obj F) ≫
        (smallEtalePushforward f').map ((sqPullIso f g f' g' h.w.symm).inv.app F) := by
  rw [bcMap_eq_baseChangeSq h]
  exact pullback_unit_baseChangeSq f g f' g' h.w.symm F

end WeilConjectures.CurveTrace.Trace.Curve.FinalMate



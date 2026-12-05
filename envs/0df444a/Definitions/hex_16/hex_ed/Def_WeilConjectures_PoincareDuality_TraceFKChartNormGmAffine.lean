-- Prove2me | Definitions.hex_16.hex_ed.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGmAffine
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:55:28.405126+00:00
-- url     : https://prove2.me/theorems/16edfee8-5fbe-5f8e-961a-fb761f0bb8bd
-- title:
--   The norm on units over affine étale objects
-- statement:
--   Here $f:X\to Y$ is finite and flat over a locally noetherian $Y$, and the norm of $f$ sends functions on $f^{-1}(V)$ to functions on $V$. `chartNormOver f V` is the norm over an affine étale $V$; `chartNormGmApp` its restriction to units, natural in $V$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_1f.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffine

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm on units over affine étale objects -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [IsLocallyNoetherian Y]

/-- The projection `f^{-1}(V) ⟶ V`. -/
private abbrev affineProjection (V : Y.Etale) :
    ((smallEtaleBaseChange f).obj V).left ⟶ V.left :=
  pullback.fst V.hom f

set_option backward.isDefEq.respectTransparency.types false in
private theorem projectionFinite (V : Y.Etale) : IsFinite (affineProjection f V) := by
  let g : V.left ⟶ Y := V.hom
  have h : MorphismProperty.IsStableUnderBaseChange (@IsFinite : MorphismProperty Scheme.{0}) :=
    inferInstance
  exact h.of_isPullback (IsPullback.of_hasPullback g f).flip ‹IsFinite f›

set_option backward.isDefEq.respectTransparency.types false in
private theorem projectionFlat (V : Y.Etale) : Flat (affineProjection f V) := by
  let g : V.left ⟶ Y := V.hom
  exact Flat.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback g f).flip ‹Flat f›

set_option backward.isDefEq.respectTransparency.types false in

/-- The norm from functions on `f^{-1}(V)` to functions on `V`, for affine `V`. -/
def chartNormOver (V : Y.Etale) [IsAffine V.left] :
    Γ(((smallEtaleBaseChange f).obj V).left, ⊤) →* Γ(V.left, ⊤) := by
  have : Etale V.hom := V.prop
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (Y := Y) V.hom
  have : IsFinite (affineProjection f V) := projectionFinite f V
  have : Flat (affineProjection f V) := projectionFlat f V
  have : IsAffine ((smallEtaleBaseChange f).obj V).left :=
    isAffine_of_isAffineHom (affineProjection f V)
  exact chartAffineNorm (affineProjection f V)

/-- The norm on units over an affine étale `V`. -/
def chartNormGmApp (V : Y.Etale) [IsAffine V.left] :
    ((smallEtalePushforward f).obj (Gm X)).obj.obj (op V) ⟶ (Gm Y).obj.obj (op V) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Units.map (chartNormOver f V)).toAdditive.comp AddEquiv.ulift.toAddMonoidHom))

set_option backward.isDefEq.respectTransparency.types false in
theorem chartNormGmApp_unit (V : Y.Etale) [IsAffine V.left]
    (s : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    (Gm.unit Y (chartNormGmApp f V s) : Γ(V.left, ⊤)) =
      chartNormOver f V (Gm.unit X s : Γ(((smallEtaleBaseChange f).obj V).left, ⊤)) := rfl

omit [IsFinite f] [Flat f] [IsLocallyNoetherian Y] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormGm_square {U V : Y.Etale} (a : U ⟶ V) :
    IsPullback ((smallEtaleBaseChange f).map a).left
      (affineProjection f U) (affineProjection f V) a.left := by
  have ha : a.left ≫ V.hom = U.hom := a.w
  have hfst : ((smallEtaleBaseChange f).map a).left ≫ affineProjection f V =
      affineProjection f U ≫ a.left := by
    change ((Over.pullback f).map ((Scheme.Etale.forget Y).map a)).left ≫
      pullback.fst V.hom f = pullback.fst U.hom f ≫ a.left
    exact pullback.lift_fst _ _ _
  have hsnd : ((smallEtaleBaseChange f).map a).left ≫ pullback.snd V.hom f =
      pullback.snd U.hom f := ((smallEtaleBaseChange f).map a).w
  refine IsPullback.of_right ?_ hfst (IsPullback.of_hasPullback V.hom f).flip
  change IsPullback (((smallEtaleBaseChange f).map a).left ≫ pullback.snd V.hom f)
    (pullback.fst U.hom f) f (a.left ≫ V.hom)
  rw [hsnd, ha]
  exact (IsPullback.of_hasPullback U.hom f).flip

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGmApp_naturality {U V : Y.Etale} (a : U ⟶ V)
    [IsAffine U.left] [IsAffine V.left] :
    ((smallEtalePushforward f).obj (Gm X)).obj.map a.op ≫ chartNormGmApp f U =
      chartNormGmApp f V ≫ (Gm Y).obj.map a.op := by
  have : Etale U.hom := U.prop
  have : Etale V.hom := V.prop
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian (Y := Y) U.hom
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian (Y := Y) V.hom
  have : IsFinite (affineProjection f U) := projectionFinite f U
  have : Flat (affineProjection f U) := projectionFlat f U
  have : IsAffine ((smallEtaleBaseChange f).obj U).left :=
    isAffine_of_isAffineHom (affineProjection f U)
  have : IsFinite (affineProjection f V) := projectionFinite f V
  have : Flat (affineProjection f V) := projectionFlat f V
  have : IsAffine ((smallEtaleBaseChange f).obj V).left :=
    isAffine_of_isAffineHom (affineProjection f V)
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  apply Gm.unit_injective Y
  apply Units.ext
  change (Gm.unit Y ((((smallEtalePushforward f).obj (Gm X)).obj.map a.op ≫
    chartNormGmApp f U) s)).val =
    (Gm.unit Y ((chartNormGmApp f V ≫ (Gm Y).obj.map a.op) s)).val
  simp only [ConcreteCategory.comp_apply, chartNormGmApp_unit, Gm.unit_map]
  change chartAffineNorm (affineProjection f U)
      (((smallEtaleBaseChange f).map a).left.appTop (Gm.unit X s).val) =
    a.left.appTop (chartAffineNorm (affineProjection f V) (Gm.unit X s).val)
  exact chartAffineNorm_baseChange _ _ _ _ (chartNormGm_square f a) _

end WeilConjectures.PoincareDuality.TraceFK



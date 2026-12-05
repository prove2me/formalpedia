-- Prove2me | Definitions.hex_77.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericInclSections
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGenericInclSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:03.20791+00:00
-- url     : https://prove2.me/theorems/770df1c0-568a-5d82-bcac-15bacb1038f7
-- title:
--   The generic norm extends the norm on units, on sections
-- statement:
--   The same compatibility on sections over affine étale objects.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact
import Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding
import Definitions.hex_0e.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite
import Definitions.hex_45.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericEval

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic norm extends the norm on units, on sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f] [IsFinite f]

set_option backward.isDefEq.respectTransparency.types false in
omit [IsIntegral X] [IsIntegral Y] in
private theorem chartNormGenericIncl_input {X' Y' : Scheme.{0}}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {v : Y' ⟶ Y} {u : X' ⟶ X}
    (h : IsPullback u g f v) (V : Y.Etale) :
    (chartNormSquareRestriction h V).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj V).hom u = chartNormBaseChangeMap h V :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormGenericIncl_section (V : Y.Etale)
    (z : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    let h := chartGenericMap_isPullback f
    (Gm (Spec X.functionField)).obj.map (chartNormSquareRestriction h V).op
      ((incl X).hom.app (op ((smallEtaleBaseChange f).obj V)) z) =
        Gm.mk (Spec X.functionField)
          (Units.map (chartNormBaseChangeMap h V).appTop.hom.toMonoidHom (Gm.unit X z)) := by
  dsimp only
  apply Gm.unit_injective
  apply Units.ext
  rw [Gm.unit_map, incl_unit, Gm.unit_mk]
  change ((chartNormSquareRestriction (chartGenericMap_isPullback f) V).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj V).hom (genericMap X)).appTop
      (Gm.unit X z).val =
    (chartNormBaseChangeMap (chartGenericMap_isPullback f) V).appTop (Gm.unit X z).val
  rw [chartNormGenericIncl_input]

variable [Flat f] [IsLocallyNoetherian Y]
  [IsFinite (Spec.map (chartFunctionFieldMap f))]
  [Flat (Spec.map (chartFunctionFieldMap f))]

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormGenericIncl_value (V : Y.Etale) [IsAffine V.left]
    [IsAffine ((smallEtaleBaseChange (genericMap Y)).obj V).left]
    (z : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    let h := chartGenericMap_isPullback f
    let g := Spec.map (chartFunctionFieldMap f)
    let V' := (smallEtaleBaseChange (genericMap Y)).obj V
    let z' := Gm.mk (Spec X.functionField)
      (Units.map (chartNormBaseChangeMap h V).appTop.hom.toMonoidHom (Gm.unit X z))
    (chartNormGm g).hom.app (op V') z' =
      (incl Y).hom.app (op V) ((chartNormGm f).hom.app (op V) z) := by
  intro h g V' z'
  apply Gm.unit_injective (Spec Y.functionField) (U := V')
  apply Units.ext
  have hb := chartNormGm_baseChange_units h V z
  have hi := incl_unit V ((chartNormGm f).hom.app (op V) z)
  exact hb.trans hi.symm

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormBaseChange_isAffine {Y' Y : Scheme.{0}} (v : Y' ⟶ Y)
    (hv : IsAffineHom v) (V : Y.Etale) (hV : IsAffine V.left) :
    IsAffine ((smallEtaleBaseChange v).obj V).left := by
  change IsAffine (pullback V.hom v)
  let p : pullback V.hom v ⟶ V.left := pullback.fst V.hom v
  have hp : IsAffineHom p :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) V.hom v hv
  exact @isAffine_of_isAffineHom _ _ p hp hV

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormSquareComparison_eval
    {S T S' T' : Scheme.{0}} {p : S ⟶ T} {q : S' ⟶ T'}
    {u : S' ⟶ S} {v : T' ⟶ T} (h : IsPullback u q p v) (V : T.Etale)
    (F : SmallEtaleAbelianSheaf S') (w : u ≫ p = q ≫ v)
    (z : ToType (((smallEtalePushforward p).obj
      ((smallEtalePushforward u).obj F)).obj.obj (op V))) :
    (chartNormSquareComparison w F).hom.app (op V) z =
      F.obj.map (chartNormSquareRestriction h V).op z :=
  ConcreteCategory.congr_hom (chartNormSquareComparison_named_app h V F w) z

omit [Flat f] [IsLocallyNoetherian Y]
  [IsFinite (Spec.map (chartFunctionFieldMap f))]
  [Flat (Spec.map (chartFunctionFieldMap f))] in
set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormGenericIncl_compare (V : Y.Etale)
    (z : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    let h := chartGenericMap_isPullback f
    (chartNormGenericComparison f).hom.app (op V)
      ((incl X).hom.app (op ((smallEtaleBaseChange f).obj V)) z) =
        Gm.mk (Spec X.functionField)
          (Units.map (chartNormBaseChangeMap h V).appTop.hom.toMonoidHom (Gm.unit X z)) := by
  intro h
  let F := Gm (Spec X.functionField)
  let z₀ := (incl X).hom.app (op ((smallEtaleBaseChange f).obj V)) z
  exact (chartNormSquareComparison_eval h V F (chart_genericMap_comm f) z₀).trans
    (chartNormGenericIncl_section f V z)

set_option maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormGenericIncl_point (V : Y.Etale) [IsAffine V.left]
    (z : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    (chartNormGeneric f).hom.app (op V)
      ((incl X).hom.app (op ((smallEtaleBaseChange f).obj V)) z) =
        (incl Y).hom.app (op V) ((chartNormGm f).hom.app (op V) z) := by
  let g := Spec.map (chartFunctionFieldMap f)
  let V' := (smallEtaleBaseChange (genericMap Y)).obj V
  have hAff : IsAffineHom (genericMap Y) :=
    ⟨fun U _ ↦ EmbedGlobal.isAffineOpen_preimage_specField (genericMap Y) U⟩
  have : IsAffine V'.left := chartNormBaseChange_isAffine (genericMap Y) hAff V ‹IsAffine V.left›
  let z₀ := (incl X).hom.app (op ((smallEtaleBaseChange f).obj V)) z
  let z₁ := Gm.mk (Spec X.functionField)
    (Units.map (chartNormBaseChangeMap (chartGenericMap_isPullback f) V).appTop.hom.toMonoidHom
      (Gm.unit X z))
  have hEval :
      (chartNormGeneric f).hom.app (op V) z₀ =
        (chartNormGm g).hom.app (op V') ((chartNormGenericComparison f).hom.app (op V) z₀) :=
    chartNormGeneric_eval f V z₀
  have hRestrict :
      (chartNormGm g).hom.app (op V') ((chartNormGenericComparison f).hom.app (op V) z₀) =
        (chartNormGm g).hom.app (op V') z₁ :=
    congrArg (fun s ↦ (chartNormGm g).hom.app (op V') s) (chartNormGenericIncl_compare f V z)
  have hEnd :
      (chartNormGm g).hom.app (op V') z₁ =
        (incl Y).hom.app (op V) ((chartNormGm f).hom.app (op V) z) :=
    chartNormGenericIncl_value f V z
  exact hEval.trans (hRestrict.trans hEnd)

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartNormGenericIncl_read_comp
    {X₀ Y₀ : Scheme.{0}} (p : X₀ ⟶ Y₀)
    {A B : SmallEtaleAbelianSheaf X₀} {C D : SmallEtaleAbelianSheaf Y₀}
    (a : A ⟶ B) (b : (smallEtalePushforward p).obj B ⟶ D)
    (c : (smallEtalePushforward p).obj A ⟶ C) (d : C ⟶ D)
    (V : Y₀.Etale)
    (z : ToType (((smallEtalePushforward p).obj A).obj.obj (op V)))
    (h : b.hom.app (op V) (a.hom.app (op ((smallEtaleBaseChange p).obj V)) z) =
      d.hom.app (op V) (c.hom.app (op V) z)) :
    ((smallEtalePushforward p).map a ≫ b).hom.app (op V) z =
      (c ≫ d).hom.app (op V) z := by
  rw [sheafHom_comp_app, sheafHom_comp_app, smallEtalePushforward_map_app]
  exact h

set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGenericIncl_affine (V : Y.Etale) [IsAffine V.left]
    (z : ToType (((smallEtalePushforward f).obj (Gm X)).obj.obj (op V))) :
    ((smallEtalePushforward f).map (incl X) ≫ chartNormGeneric f).hom.app (op V) z =
      (chartNormGm f ≫ incl Y).hom.app (op V) z :=
  chartNormGenericIncl_read_comp f (incl X) (chartNormGeneric f) (chartNormGm f) (incl Y) V z
    (chartNormGenericIncl_point f V z)

end WeilConjectures.PoincareDuality.TraceFK



-- Prove2me | Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
-- name    : WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:05.958974+00:00
-- url     : https://prove2.me/theorems/527e1cf3-f3f4-5a89-901c-afd9b88c08f1
-- title:
--   Pushforward of divisors as a map of sheaves
-- statement:
--   `chartDivisorPush`: the map $f_*\mathrm{Div}_X\to\mathrm{Div}_Y$ summing over fibres.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_c7.hex_16.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorPointLift_naturality
import Definitions.hex_b6.hex_fc.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of divisors as a map of sheaves -/

open private WeilConjectures.PoincareDuality.TraceFK.chartDivisorSum from Definitions.hex_b6.hex_fc.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy1

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK
open private chartDivisorSum from Definitions.hex_b6.hex_fc.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy1

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in
private theorem chartDivisorSum_naturality {V W : Y.Etale} (a : W ⟶ V)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj W) :
    chartDivisorSum f cX cY hf V φ ((etalePt (kPts cY)).map a y) =
      chartDivisorSum f cX cY hf W (φ ∘ (etalePt (kPts cX)).map ((smallEtaleBaseChange f).map a)) y := by
  let z := (etalePt (kPts cY)).map a y
  have h : z.1 ≫ V.hom = y.1 ≫ W.hom :=
    (Category.assoc _ _ _).trans (congrArg (y.1 ≫ ·) (MorphismProperty.Over.w a))
  let : Finite (FibPt f (z.1 ≫ V.hom)) := fibPt_finite
  let : Finite (FibPt f (y.1 ≫ W.hom)) := fibPt_finite
  let : Fintype (FibPt f (z.1 ≫ V.hom)) := Fintype.ofFinite _
  let : Fintype (FibPt f (y.1 ≫ W.hom)) := Fintype.ofFinite _
  let e : FibPt f (z.1 ≫ V.hom) ≃ FibPt f (y.1 ≫ W.hom) :=
    { toFun := fun t ↦ ⟨t.1, t.2.trans h⟩
      invFun := fun t ↦ ⟨t.1, t.2.trans h.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [chartDivisorSum, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e _ _ (fun t ↦
    congrArg φ (WeilConjectures.PoincareDuality.TraceFK.chartDivisorPointLift_naturality f cX cY hf a y (e t) t rfl).symm)

variable [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

omit [IsIntegral Y] [SmoothOfRelativeDimension 1 cY] in
include hf in
private theorem chartDivisorSum_mem (V : Y.Etale)
    (z : ToType ((Dq cX).obj.obj (op ((smallEtaleBaseChange f).obj V)))) :
    chartDivisorSum f cX cY hf V (Cech.val z) ∈ Cech.Dsub (etalePt (kPts cY)) (qcObj Y) V := by
  classical
  intro W a hW
  let W' := (smallEtaleBaseChange f).obj W
  let b := (smallEtaleBaseChange f).map a
  let p : W'.left ⟶ W.left := pullback.fst W.hom f
  have : CompactSpace W.left := hW
  have : IsFinite p := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback W.hom f).flip ‹IsFinite f›
  have hW' : W' ∈ qcObj X := QuasiCompact.compactSpace_of_compactSpace p
  let ψ := Cech.val z ∘ (etalePt (kPts cX)).map b
  have hψ : (Function.support ψ).Finite := z.down.2 W' b hW'
  refine (hψ.image (chartDivisorPointMap f cX cY hf W)).subset ?_
  intro y hy
  change chartDivisorSum f cX cY hf V (Cech.val z) ((etalePt (kPts cY)).map a y) ≠ 0 at hy
  rw [chartDivisorSum_naturality] at hy
  by_contra hn
  apply hy
  let : Finite (FibPt f (y.1 ≫ W.hom)) := fibPt_finite
  let : Fintype (FibPt f (y.1 ≫ W.hom)) := Fintype.ofFinite _
  rw [chartDivisorSum, finsum_eq_sum_of_fintype]
  apply Finset.sum_eq_zero
  intro t _
  by_contra ht
  exact hn ⟨chartDivisorPointLift f cX cY hf W y t, ht,
    chartDivisorPointLift_map f cX cY hf W y t⟩

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- The pushforward of divisors `f_* Div_X ⟶ Div_Y`, summing over fibres. -/
def chartDivisorPush : (smallEtalePushforward f).obj (Dq cX) ⟶ Dq cY where
  hom :=
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun z ↦ Cech.mkD (chartDivisorSum f cX cY hf V.unop (Cech.val z))
            (chartDivisorSum_mem f cX cY hf V.unop z)
          map_zero' := by
            apply Cech.val_injective
            funext y
            change chartDivisorSum f cX cY hf V.unop (fun _ ↦ (0 : ℤ)) y = 0
            simp [chartDivisorSum]
          map_add' := fun z z' ↦ by
            apply Cech.val_injective
            funext y
            let : Finite (FibPt f (y.1 ≫ V.unop.hom)) := fibPt_finite
            let : Fintype (FibPt f (y.1 ≫ V.unop.hom)) := Fintype.ofFinite _
            change chartDivisorSum f cX cY hf V.unop (Cech.val z + Cech.val z') y =
              chartDivisorSum f cX cY hf V.unop (Cech.val z) y +
                chartDivisorSum f cX cY hf V.unop (Cech.val z') y
            simp only [chartDivisorSum, finsum_eq_sum_of_fintype,
              Pi.add_apply, Finset.sum_add_distrib] }
      naturality := fun V W a ↦ by
        ext z
        apply Cech.val_injective
        funext y
        exact (chartDivisorSum_naturality f cX cY hf a.unop (Cech.val z) y).symm }

end WeilConjectures.PoincareDuality.TraceFK



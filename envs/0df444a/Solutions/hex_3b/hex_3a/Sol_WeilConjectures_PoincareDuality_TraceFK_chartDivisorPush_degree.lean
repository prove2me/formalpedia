-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_degree
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:23.980232+00:00
-- url     : https://prove2.me/submissions/282ba9d1-d542-434e-aaa4-8b7148247e22

import Mathlib
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_degree`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)

include hf in
private def chartDivisorSum (V : Y.Etale)
    (φ : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V) → ℤ)
    (y : (etalePt (kPts cY)).obj V) : ℤ := by
  let : Finite (FibPt f (y.1 ≫ V.hom)) := fibPt_finite
  exact ∑ᶠ t : FibPt f (y.1 ≫ V.hom), φ (chartDivisorPointLift f cX cY hf V y t)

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
    congrArg φ (chartDivisorPointLift_naturality f cX cY hf a y (e t) t rfl).symm)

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

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem chartSum_fibres {α β : Type} (p : α → β) (D : α →₀ ℤ) :
    (∑ᶠ y : β, ∑ᶠ a : {a // p a = y}, D a.1) = ∑ᶠ a : α, D a := by
  classical
  let T (y : β) := ∑ᶠ a : {a // p a = y}, D a.1
  have hT (y : β) : T y = ∑ a ∈ D.support with p a = y, D a := by
    change (∑ᶠ a : {a // p a = y}, D a.1) = _
    rw [finsum_subtype_eq_finsum_cond (fun a ↦ p a = y)]
    apply finsum_mem_eq_sum_of_subset
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ha.2, ha.1⟩
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hs : Function.support T ⊆ ↑(D.support.image p) := by
    intro y hy
    by_contra h
    apply hy
    rw [hT]
    apply Finset.sum_eq_zero
    intro a ha
    exact (h (Finset.mem_image.mpr ⟨a, (Finset.mem_filter.mp ha).1,
      (Finset.mem_filter.mp ha).2⟩)).elim
  have hD : Function.support (D : α → ℤ) ⊆ ↑D.support :=
    fun _ ha ↦ Finsupp.mem_support_iff.mpr ha
  change (∑ᶠ y, T y) = ∑ᶠ a, D a
  rw [finsum_eq_sum_of_support_subset T hs, finsum_eq_sum_of_support_subset D hD]
  simp_rw [hT]
  exact Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem p ha) D

variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
  [SmoothOfRelativeDimension 1 cY]

set_option backward.isDefEq.respectTransparency.types false in
include hf in

/-- Pushforward of divisors preserves the total degree -/
theorem _root_.solution (V : Y.Etale) [CompactSpace V.left]
    (z : ToType ((Dq cX).obj.obj (op ((smallEtaleBaseChange f).obj V)))) :
    (∑ᶠ y : (etalePt (kPts cY)).obj V,
      Cech.val ((chartDivisorPush f cX cY hf).hom.app (op V) z) y) =
      ∑ᶠ t : (etalePt (kPts cX)).obj ((smallEtaleBaseChange f).obj V), Cech.val z t := by
  let W := (smallEtaleBaseChange f).obj V
  let g : W.left ⟶ V.left := pullback.fst V.hom f
  have : IsFinite g := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsFinite) (IsPullback.of_hasPullback V.hom f).flip ‹IsFinite f›
  have hW : W ∈ qcObj X := QuasiCompact.compactSpace_of_compactSpace g
  have hz : (Function.support (Cech.val z)).Finite := by
    have h := z.down.2 W (𝟙 W) hW
    convert h using 2
    funext t
    simp
  let D := Finsupp.ofSupportFinite (Cech.val z) hz
  let p := chartDivisorPointMap f cX cY hf V
  have h (y : (etalePt (kPts cY)).obj V) :
      Cech.val ((chartDivisorPush f cX cY hf).hom.app (op V) z) y =
        ∑ᶠ t : {t // p t = y}, D t.1 := by
    change (∑ᶠ t : FibPt f (y.1 ≫ V.hom), Cech.val z
      (chartDivisorPointLift f cX cY hf V y t)) = _
    exact finsum_comp_equiv (chartDivisorFibreEquiv f cX cY hf V y)
      (f := fun t : {t // p t = y} ↦ D t.1)
  simp_rw [h]
  exact chartSum_fibres p D

end WeilConjectures.PoincareDuality.TraceFK
end

end

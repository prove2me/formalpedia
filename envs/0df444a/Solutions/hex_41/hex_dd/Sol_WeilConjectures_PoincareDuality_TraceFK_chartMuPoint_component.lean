-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartMuPoint_component
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:34.566025+00:00
-- url     : https://prove2.me/submissions/c2ad50b4-8bbb-46f4-bb10-7294fb2762f2

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Definitions.hex_8f.hex_f3.Def_WeilConjectures_PoincareDuality_TraceFKChartNormMuPoint
import Theorems.hex_1b.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartMuFlat_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartMuPoint_component`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

lemma stalkMap_naturality_general (t : FibPt f s) {G G' : SmallEtaleAbelianSheaf Y}
    (φ : G ⟶ G') :
    (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePushforward f).map φ) ≫
        stalkMap f s G' t =
      stalkMap f s G t ≫ (Scheme.pointSmallEtale t.1).sheafFiber.map φ := by
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ (fun V x ↦ ?_)
  change (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫
      (Scheme.pointSmallEtale _).presheafFiber.map ((smallEtalePushforward _).map φ).hom ≫ _ =
    (Scheme.pointSmallEtale _).toPresheafFiber V x _ ≫ _ ≫
      (Scheme.pointSmallEtale t.1).presheafFiber.map φ.hom
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc, toPresheafFiber_stalkMap,
    toPresheafFiber_stalkMap_assoc, GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

end WeilConjectures.TraceFormula.Noether
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {k K : Type} [Field k] [Field K] [IsSepClosed K] {Y : Scheme.{0}}
  (s : Spec (.of K) ⟶ Y)

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc]
theorem chartMuPointEval_germ (n : ℕ) (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (Scheme.pointSmallEtale s).toPresheafFiber V x (mu Y n).obj ≫ chartMuPointEval s n =
      (kernel.ι (n • 𝟙 (Gm Y))).hom.app (op V) ≫ chartGmPointApp s V x := by
  let pt := Scheme.pointSmallEtale s
  let i := kernel.ι (n • 𝟙 (Gm Y))
  change pt.toPresheafFiber V x (mu Y n).obj ≫
      pt.presheafFiber.map i.hom ≫ chartGmPointEval s = _
  rw [← Category.assoc, pt.toPresheafFiber_naturality, Category.assoc, chartGmPointEval_germ]

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Noether (stalkMap_naturality_general)

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in
private theorem chartGmApp_beta {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type}
    [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s)
    (V : Y.Etale) (x : (Scheme.pointSmallEtale s).fiber.obj V) :
    (betaGm f).hom.app (op V) ≫
      chartGmPointApp t.val ((smallEtaleBaseChange f).obj V) (liftPt f s t x) =
      chartGmPointApp s V x := by
  let p : ((smallEtaleBaseChange f).obj V).left ⟶ V.left := pullback.fst V.hom f
  let r := (liftPt f s t x).left
  change unitsAb.map p.appTop ≫ unitsAb.map (chartPointRingEval r) =
    unitsAb.map (chartPointRingEval x.left)
  have h : r ≫ p = x.left := fibLift_fst f s x.left (Over.w x) t
  exact (unitsAb.map_comp _ _).symm.trans
    (congrArg unitsAb.map ((chartPointRingEval_comp r p).symm.trans
      (congrArg (fun q : Spec (.of K) ⟶ V.left ↦ chartPointRingEval q) h)))

set_option backward.isDefEq.respectTransparency.types false in
theorem chartMuPoint_beta {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type}
    [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s) (n : ℕ) :
    (Scheme.pointSmallEtale s).sheafFiber.map (betaMu f n) ≫
      stalkMap f s (mu X n) t ≫ chartMuPointEval t.val n = chartMuPointEval s n := by
  let pt := Scheme.pointSmallEtale s
  apply pt.presheafFiber_hom_ext
  intro V x
  let V' := (smallEtaleBaseChange f).obj V
  let x' := liftPt f s t x
  let ιX := kernel.ι (n • 𝟙 (Gm X))
  let ιY := kernel.ι (n • 𝟙 (Gm Y))
  have hι := NatTrans.congr_app
    (congrArg (fun k ↦ k.hom) (betaMu_ι f n)) (op V)
  change (betaMu f n).hom.app (op V) ≫ ιX.hom.app (op V') =
    ιY.hom.app (op V) ≫ (betaGm f).hom.app (op V) at hι
  calc
    _ = (betaMu f n).hom.app (op V) ≫
        (Scheme.pointSmallEtale t.val).toPresheafFiber V' x' (mu X n).obj ≫
        chartMuPointEval t.val n := by
      let E := chartMuPointEval t.val n
      let m := stalkMap f s (mu X n) t
      change pt.toPresheafFiber V x (mu Y n).obj ≫ pt.presheafFiber.map (betaMu f n).hom ≫
        m ≫ E = _
      exact (pt.toPresheafFiber_naturality_assoc (betaMu f n).hom V x (m ≫ E)).trans
        (congrArg (fun k ↦ (betaMu f n).hom.app (op V) ≫ k)
          (toPresheafFiber_stalkMap_assoc f s (mu X n) t V x E))
    _ = (betaMu f n).hom.app (op V) ≫
        ιX.hom.app (op V') ≫ chartGmPointApp t.val V' x' := by
      exact congrArg (fun k ↦ (betaMu f n).hom.app (op V) ≫ k)
        (chartMuPointEval_germ t.val n V' x')
    _ = ιY.hom.app (op V) ≫ chartGmPointApp s V x := by
      let E := chartGmPointApp t.val V' x'
      exact (Category.assoc _ _ E).symm.trans
        ((congrArg (fun k ↦ k ≫ E) hι).trans
          ((Category.assoc _ _ E).trans
            (congrArg (fun k ↦ ιY.hom.app (op V) ≫ k) (chartGmApp_beta f s t V x))))
    _ = _ := (chartMuPointEval_germ s n V x).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Evaluation of μ_n at points of the fibre -/
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) {K : Type}
    [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y) (t : FibPt f s) (n : ℕ) :
    (componentIso f s (mu Y n) t).hom ≫ chartMuPointEval s n =
      (Scheme.pointSmallEtale t.val).sheafFiber.map (flat f (betaMu f n)) ≫
        chartMuPointEval t.val n := by
  rcases t with ⟨t, ht⟩
  subst s
  let s := t ≫ f
  let a : FibPt f s := ⟨t, rfl⟩
  let pt := Scheme.pointSmallEtale s
  let e := componentIso f s (mu Y n) a
  let m := flat f (betaMu f n)
  apply (cancel_epi e.inv).1
  rw [Iso.inv_hom_id_assoc]
  let A := pt.sheafFiber.map ((adjG f).unit.app (mu Y n))
  let B := stalkMap f s ((smallEtalePullback f).obj (mu Y n)) a
  let M := (Scheme.pointSmallEtale t).sheafFiber.map m
  let E := chartMuPointEval t n
  let N := pt.sheafFiber.map ((smallEtalePushforward f).map m)
  let D := stalkMap f s (mu X n) a
  let P := pt.sheafFiber.map (betaMu f n)
  have h : e.inv = A ≫ B := (unit_stalkMap f t (mu Y n)).symm
  have hNM : B ≫ M = N ≫ D := (stalkMap_naturality_general f s a m).symm
  have hAN : A ≫ N = P :=
    (pt.sheafFiber.map_comp ((adjG f).unit.app (mu Y n))
      ((smallEtalePushforward f).map m)).symm.trans
      (congrArg pt.sheafFiber.map (chartMuFlat_unit f n))
  change chartMuPointEval s n = e.inv ≫ M ≫ E
  symm
  calc
    e.inv ≫ M ≫ E = ((A ≫ B) ≫ M) ≫ E :=
      (congrArg (fun k ↦ k ≫ M ≫ E) h).trans (Category.assoc _ _ _).symm
    _ = (A ≫ (B ≫ M)) ≫ E :=
      congrArg (fun k ↦ k ≫ E) (Category.assoc A B M)
    _ = ((A ≫ N) ≫ D) ≫ E :=
      congrArg (fun k ↦ k ≫ E)
        ((congrArg (fun k ↦ A ≫ k) hNM).trans (Category.assoc A N D).symm)
    _ = P ≫ D ≫ E :=
      (congrArg (fun k ↦ (k ≫ D) ≫ E) hAN).trans (Category.assoc P D E)
    _ = chartMuPointEval s n := chartMuPoint_beta f s a n

end WeilConjectures.PoincareDuality.TraceFK
end

end

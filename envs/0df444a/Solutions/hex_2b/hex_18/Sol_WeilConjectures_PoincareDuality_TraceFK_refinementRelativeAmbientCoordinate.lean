-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.refinementRelativeAmbientCoordinate
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:50:58.207762+00:00
-- url     : https://prove2.me/submissions/a6e1d16c-b589-49a7-b6c1-5399f53536fe

import Mathlib
import Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient
import Theorems.hex_15.hex_8f.Thm_WeilConjectures_Etale_TraceFlat_componentIso_comp
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.refinementRelativeAmbientCoordinate`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.refinementTargetRestriction WeilConjectures.PoincareDuality.TraceFK.supportRestriction from Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK
open private refinementTargetRestriction supportRestriction from Definitions.hex_08.hex_ca.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativeCoefficient

local notation "PB" => smallEtalePullback

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

private theorem forgetSupport_eq_counit {W : Scheme.{0}} (i : U ⟶ W) [IsOpenImmersion i]
    (f : W ⟶ Y) :
    (forgetSupport i f).app F =
      (shriek i).map (supportRestriction F i f).hom ≫
        (shriekAdj i).counit.app ((PB f).obj F) := by
  simp only [forgetSupport, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, Functor.associator_hom_app, Functor.rightUnitor_hom_app,
    Category.id_comp, supportRestriction]
  rfl

private theorem paste_counit {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (I : C ⥤ D) (J : E ⥤ D)
    {V W Z : C} {A B B' T : E}
    (u : V ⟶ W) (ε : W ⟶ Z)
    (k : I.obj V ⟶ J.obj A) (k' : I.obj W ⟶ J.obj B)
    (v : A ⟶ B) (w : B ⟶ T) (a : B' ≅ T) (c : J.obj T ⟶ I.obj Z)
    (h₀ : I.map u ≫ k' = k ≫ J.map v) (h₁ : k' ≫ J.map w ≫ c = I.map ε) :
    (k ≫ J.map (v ≫ w ≫ a.inv)) ≫ J.map a.hom ≫ c = I.map (u ≫ ε) := by
  rw [Category.assoc, ← J.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, J.map_comp]
  rw [← reassoc_of% h₀, h₁, I.map_comp]

set_option backward.isDefEq.respectTransparency.types false in
private theorem refinementTarget_forget :
    (forgetSupport j (r ≫ p)).app F ≫ (smallEtalePullbackComp r p).hom.app F =
      (shriek j).map (refinementTargetRestriction j p F).hom ≫
        (shriekAdj j).counit.app ((PB r).obj ((PB p).obj F)) := by
  let J := shriek j
  let a := (supportRestriction F j (r ≫ p)).hom
  let β := (smallEtalePullbackComp r p).hom.app F
  have hn := (shriekAdj j).counit.naturality β
  change J.map ((restr j).map β) ≫ _ = _ ≫ β at hn
  rw [forgetSupport_eq_counit, Category.assoc, ← hn, ← J.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementRelativePullMap_forget :
    refinementRelativePullMap j j' h p F ≫ (forgetSupport j (r ≫ p)).app F ≫
      (smallEtalePullbackComp r p).hom.app F =
    (PB r).map ((forgetSupport j' p).app F) := by
  rw [refinementTarget_forget, forgetSupport_eq_counit]
  let B := (PB p).obj F
  let k := (shriekCartesianIso j' r (𝟙 U) j h).hom
  let a := (supportRestriction F j' p).hom
  let c := (restrCartesianMate j' r (𝟙 U) j h).app B
  let d := refinementTargetRestriction j (r := r) p F
  exact paste_counit (PB r) (shriek j) ((shriek j').map a)
    ((shriekAdj j').counit.app B) (k.app _) (k.app _) ((PB (𝟙 U)).map a) c d
    ((shriekAdj j).counit.app ((PB r).obj B)) (k.naturality a)
    (shriekCartesian_counit j' r (𝟙 U) j h B)

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem compare_coordinate {C : Type*} [Category* C] {A B D E H J S : C}
    (l : A ⟶ B) (e : B ⟶ D) (q : D ⟶ E) (m : A ⟶ H) (n : B ⟶ J)
    (v : H ≅ J) (b : E ⟶ J) (c : E ≅ S) (d : H ≅ S)
    (h₀ : e ≫ q ≫ b = n) (h₁ : l ≫ n = m ≫ v.hom)
    (h₂ : c.inv ≫ b = d.inv ≫ v.hom) :
    l ≫ e ≫ q ≫ c.hom = m ≫ d.hom := by
  have hb : b = c.hom ≫ d.inv ≫ v.hom := by
    rw [← h₂, Iso.hom_inv_id_assoc]
  apply (cancel_mono (d.inv ≫ v.hom)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hb, h₀, h₁]

set_option backward.isDefEq.respectTransparency.types false in

/-- The relative comparison along a refinement, in coordinates -/
theorem _root_.solution {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt (r ≫ p) s) (F : SmallEtaleAbelianSheaf Y) :
    let u : FibPt p s := ⟨t.val ≫ r, (Category.assoc _ _ _).trans t.property⟩
    (sheafFiberPullbackIso r t.val).hom.app
        ((shriek j').obj ((smallEtalePullback (j' ≫ p)).obj F)) ≫
      (Scheme.pointSmallEtale t.val).sheafFiber.map (refinementRelativePullMap j j' h p F) ≫
      (Scheme.pointSmallEtale t.val).sheafFiber.map ((forgetSupport j (r ≫ p)).app F) ≫
      (componentIso (r ≫ p) s F t).hom =
    (Scheme.pointSmallEtale u.val).sheafFiber.map ((forgetSupport j' p).app F) ≫
      (componentIso p s F u).hom := by
  intro u
  let I := (Scheme.pointSmallEtale u.val).sheafFiber (A := Ab.{1})
  let T := (Scheme.pointSmallEtale t.val).sheafFiber (A := Ab.{1})
  let X := (shriek j').obj ((smallEtalePullback (j' ≫ p)).obj F)
  let G := (smallEtalePullback p).obj F
  let a := sheafFiberPullbackIso r t.val
  let e := refinementRelativePullMap j j' h p F
  let q := (forgetSupport j (r ≫ p)).app F
  let m := (forgetSupport j' p).app F
  let b := (smallEtalePullbackComp r p).hom.app F
  let n := (smallEtalePullback r).map m
  let c := componentIso (r ≫ p) s F t
  let d := componentIso p s F u
  have he : e ≫ q ≫ b = n := refinementRelativePullMap_forget j j' h p F
  have h₀ : T.map e ≫ T.map q ≫ T.map b = T.map n := by
    rw [← T.map_comp, ← T.map_comp, he]
  have h₁ : a.hom.app X ≫ T.map n = I.map m ≫ a.hom.app G :=
    (a.hom.naturality m).symm
  have h₂ : c.inv ≫ T.map b = d.inv ≫ a.hom.app G := componentIso_comp r p s t F
  exact compare_coordinate (a.hom.app X) (T.map e) (T.map q) (I.map m)
    (T.map n) (a.app G) (T.map b) c d h₀ h₁ h₂

end WeilConjectures.PoincareDuality.TraceFK
end

end

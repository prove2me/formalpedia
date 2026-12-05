-- Prove2me | Definitions.hex_2f.hex_77.Def_WeilConjectures_Etale_TraceFlatShriekStalkSpanning
-- name    : WeilConjectures_Etale_TraceFlatShriekStalkSpanning
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:12.569515+00:00
-- url     : https://prove2.me/theorems/2f77c9dc-de87-582e-8b82-b62a67f20bdc
-- title:
--   Comparing two constructions of $j_!$
-- statement:
--   For $j:U\to X$ étale, `shriekShComparison j` identifies the sheafified presheaf extension by zero with $j_!$ (uniqueness of left adjoints); summands of the presheaf $j_!$ map to the stalk generators (private lemmas).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_8a.Def_WeilConjectures_Etale_TraceFlatShriekStalkGenerator

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparing two constructions of $j_!$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in
private lemma preShriek_backHom (F : (SmallEtaleSite U)ᵒᵖ ⥤ Ab.{1}) (W : X.Etale)
    (φ : Lifts j W) :
    ((shriekPreUnit j).app F).app (op (liftObj j W φ)) ≫
      (shriekPre j F).map (backHom j W φ).op = Sigma.ι (summand j F W) φ := by
  let Z := liftObj j W φ
  let m := backHom j W φ
  let l := selfLift j Z
  change Sigma.ι (summand j F ((etaleMap j).obj Z)) l ≫ (shriekPre j F).map m.op = _
  rw [ι_shriekPre_map]
  have h : liftMap j m l = φ := Subtype.ext (Category.id_comp φ.val)
  change F.map (liftHom j m l).op ≫ Sigma.ι (summand j F W) (liftMap j m l) = _
  exact (map_ι_congr j F h (liftHom j m l) (𝟙 Z) rfl).trans (by
    erw [op_id, F.map_id, Category.id_comp])

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriekShUnit_hom (G : SmallEtaleAbelianSheaf U) :
    ((shriekShAdj j).unit.app G).hom =
      (shriekPreUnit j).app G.obj ≫ (restrPre j).map
        (toSheafify (smallEtaleSiteTopology X) (shriekPre j G.obj)) := by
  change (sheafToPresheaf (smallEtaleSiteTopology U) Ab.{1}).map ((shriekShAdj j).unit.app G) = _
  unfold shriekShAdj
  erw [Adjunction.map_restrictFullyFaithful_unit_app]
  let S := shriekPre j G.obj
  let η := toSheafify (smallEtaleSiteTopology X) S
  let R := restrPre j
  change (((shriekPreUnit j).app G.obj ≫ R.map (𝟙 S) ≫ R.map η ≫ R.map (𝟙 _)) ≫
    R.map (𝟙 _) ≫ 𝟙 _) = (shriekPreUnit j).app G.obj ≫ R.map η
  erw [R.map_id S]
  repeat first | erw [Category.id_comp] | erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency.types false in
/-- The sheafified presheaf extension by zero identified with `j_!`. -/
private def shriekShComparison : shriekSh j ≅ shriek j :=
  (shriekShAdj j).leftAdjointUniq (shriekAdj j)

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriekShComparison_unit (G : SmallEtaleAbelianSheaf U) :
    (shriekShAdj j).unit.app G ≫ (restr j).map ((shriekShComparison j).hom.app G) =
      (shriekAdj j).unit.app G :=
  Adjunction.unit_leftAdjointUniq_hom_app (shriekShAdj j) (shriekAdj j) G

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriekStalk_preSummand (G : SmallEtaleAbelianSheaf U) (W : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj W) (φ : Lifts j W) :
    let t : FibPt j s := ⟨x.left ≫ φ.val, (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ x.left ≫ k) φ.property).trans (Over.w x))⟩
    let Z := liftObj j W φ
    let y : (Scheme.pointSmallEtale t.val).fiber.obj Z := Over.homMk x.left rfl
    let η := toSheafify (smallEtaleSiteTopology X) (shriekPre j G.obj)
    let α := (shriekShComparison j).hom.app G
    Sigma.ι (summand j G.obj W) φ ≫
      (Scheme.pointSmallEtale s).toPresheafFiber W x (shriekPre j G.obj) ≫
      (Scheme.pointSmallEtale s).presheafFiber.map η ≫
      (Scheme.pointSmallEtale s).sheafFiber.map α =
    (Scheme.pointSmallEtale t.val).toPresheafFiber Z y G.obj ≫ shriekStalkGenerator j s t G := by
  dsimp only
  let t : FibPt j s := ⟨x.left ≫ φ.val, (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ x.left ≫ k) φ.property).trans (Over.w x))⟩
  let Z := liftObj j W φ
  let y : (Scheme.pointSmallEtale t.val).fiber.obj Z := Over.homMk x.left rfl
  let η := toSheafify (smallEtaleSiteTopology X) (shriekPre j G.obj)
  let α := (shriekShComparison j).hom.app G
  let m := backHom j W φ
  let ψ := Scheme.pointSmallEtale s
  have hx : ψ.fiber.map m x = etaleImageNeighbourhood j s t Z y :=
    Over.OverMorphism.ext (Category.comp_id _)
  change _ = (Scheme.pointSmallEtale t.val).toPresheafFiber Z y G.obj ≫ _
  rw [shriekStalkGenerator_germ, ← shriekShComparison_unit]
  have hη := shriekShUnit_hom j G
  have ha : ((shriekShAdj j).unit.app G ≫ (restr j).map α).hom.app (op Z) =
      ((shriekPreUnit j).app G.obj).app (op Z) ≫
        η.app (op ((etaleMap j).obj Z)) ≫ α.hom.app (op ((etaleMap j).obj Z)) := by
    change (((shriekShAdj j).unit.app G).hom ≫ ((restr j).map α).hom).app (op Z) = _
    rw [NatTrans.comp_app, hη, NatTrans.comp_app]
    exact Category.assoc _ _ _
  erw [ha, Category.assoc, ← hx]
  let B := (etaleMap j).obj Z
  let Uη := ((shriekPreUnit j).app G.obj).app (op Z)
  have w := ψ.toPresheafFiber_w m x (shriekPre j G.obj)
  have a₂ := ψ.toPresheafFiber_naturality_assoc η B (ψ.fiber.map m x) (ψ.presheafFiber.map α.hom)
  have b := preShriek_backHom j G.obj W φ
  change _ = Uη ≫ η.app (op B) ≫ α.hom.app (op B) ≫ _
  erw [← ψ.toPresheafFiber_naturality α.hom B (ψ.fiber.map m x),
    ← a₂, ← w]
  have hb := congrArg (fun k ↦ k ≫ ψ.toPresheafFiber W x (shriekPre j G.obj) ≫
    ψ.presheafFiber.map η ≫ ψ.presheafFiber.map α.hom) b
  simp only [Category.assoc] at hb
  exact hb.symm

end WeilConjectures.Etale.TraceFlat



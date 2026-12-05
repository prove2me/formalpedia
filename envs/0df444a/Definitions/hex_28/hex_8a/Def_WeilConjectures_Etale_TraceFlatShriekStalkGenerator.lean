-- Prove2me | Definitions.hex_28.hex_8a.Def_WeilConjectures_Etale_TraceFlatShriekStalkGenerator
-- name    : WeilConjectures_Etale_TraceFlatShriekStalkGenerator
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:26.979059+00:00
-- url     : https://prove2.me/theorems/288a43e1-7604-527b-a837-408f03b07933
-- title:
--   Stalk generators of $j_!G$ at the points over a geometric point
-- statement:
--   For $j:U\to X$ étale and a geometric point $s$ of $X$ with separably closed field: `etaleImageNeighbourhood`: an étale neighbourhood of a lift $u$ of $s$ seen as a neighbourhood of $s$; `etaleRestrPresheafStalk`: the induced map from the stalk at $u$ of the restricted presheaf to the stalk at $s$; `shriekStalkGenerator j s u G`: the map $G_u\to(j_!G)_s$ induced by the unit, compatible with germs.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalk generators of $j_!G$ at the points over a geometric point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat

variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (s : Spec (.of K) ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in

/-- An étale neighbourhood of a lift of `s`, seen as a neighbourhood of `s`. -/
def etaleImageNeighbourhood (u : FibPt j s) (W : U.Etale)
    (x : (Scheme.pointSmallEtale u.val).fiber.obj W) :
    (Scheme.pointSmallEtale s).fiber.obj ((etaleMap j).obj W) :=
  Over.homMk x.left ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun m ↦ m ≫ j) (Over.w x)).trans u.property))

set_option backward.isDefEq.respectTransparency.types false in
lemma etaleImageNeighbourhood_map (u : FibPt j s) {W W' : U.Etale} (m : W ⟶ W')
    (x : (Scheme.pointSmallEtale u.val).fiber.obj W) :
    (Scheme.pointSmallEtale s).fiber.map ((etaleMap j).map m)
      (etaleImageNeighbourhood j s u W x) =
    etaleImageNeighbourhood j s u W' ((Scheme.pointSmallEtale u.val).fiber.map m x) :=
  Over.OverMorphism.ext rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- The map from the stalk of a restricted presheaf at a lift to the stalk at `s`. -/
def etaleRestrPresheafStalk (u : FibPt j s) (F : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{1}) :
    (Scheme.pointSmallEtale u.val).presheafFiber.obj ((restrPre j).obj F) ⟶
      (Scheme.pointSmallEtale s).presheafFiber.obj F :=
  (Scheme.pointSmallEtale u.val).presheafFiberDesc
    (fun W x ↦ (Scheme.pointSmallEtale s).toPresheafFiber ((etaleMap j).obj W)
      (etaleImageNeighbourhood j s u W x) F)
    (fun {_ _} m x ↦ by
      change F.map ((etaleMap j).map m).op ≫ _ = _
      rw [GrothendieckTopology.Point.toPresheafFiber_w, etaleImageNeighbourhood_map])

@[reassoc]
lemma etaleRestrPresheafStalk_germ (u : FibPt j s) (F : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{1})
    (W : U.Etale) (x : (Scheme.pointSmallEtale u.val).fiber.obj W) :
    (Scheme.pointSmallEtale u.val).toPresheafFiber W x ((restrPre j).obj F) ≫
      etaleRestrPresheafStalk j s u F =
      (Scheme.pointSmallEtale s).toPresheafFiber ((etaleMap j).obj W)
        (etaleImageNeighbourhood j s u W x) F :=
  (Scheme.pointSmallEtale u.val).toPresheafFiber_presheafFiberDesc _ _ _ _

set_option backward.isDefEq.respectTransparency.types false in

/-- The map `G_u ⟶ (j_! G)_s` for a lift `u` of `s`. -/
def shriekStalkGenerator (u : FibPt j s) (G : SmallEtaleAbelianSheaf U) :
    (Scheme.pointSmallEtale u.val).sheafFiber.obj G ⟶
      (Scheme.pointSmallEtale s).sheafFiber.obj ((shriek j).obj G) :=
  (Scheme.pointSmallEtale u.val).presheafFiber.map ((shriekAdj j).unit.app G).hom ≫
    etaleRestrPresheafStalk j s u ((shriek j).obj G).obj

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc]
lemma shriekStalkGenerator_germ (u : FibPt j s) (G : SmallEtaleAbelianSheaf U)
    (W : U.Etale) (x : (Scheme.pointSmallEtale u.val).fiber.obj W) :
    (Scheme.pointSmallEtale u.val).toPresheafFiber W x G.obj ≫ shriekStalkGenerator j s u G =
      ((shriekAdj j).unit.app G).hom.app (op W) ≫
        (Scheme.pointSmallEtale s).toPresheafFiber ((etaleMap j).obj W)
          (etaleImageNeighbourhood j s u W x) ((shriek j).obj G).obj := by
  let ψ := Scheme.pointSmallEtale u.val
  let η := ((shriekAdj j).unit.app G).hom
  let F := ((shriek j).obj G).obj
  change ψ.toPresheafFiber W x G.obj ≫
    (ψ.presheafFiber.map η ≫ etaleRestrPresheafStalk j s u F) = _
  rw [← Category.assoc]
  erw [ψ.toPresheafFiber_naturality η W x, Category.assoc]
  exact congrArg (fun k ↦ η.app (op W) ≫ k) (etaleRestrPresheafStalk_germ j s u F W x)

end WeilConjectures.Etale.TraceFlat



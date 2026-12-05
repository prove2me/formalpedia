-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_stalkGenerator
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:18.670218+00:00
-- url     : https://prove2.me/submissions/ca9c1f54-750b-47ad-a432-cdbb88f17c28

import Mathlib
import Definitions.hex_55.hex_2e.Def_WeilConjectures_Etale_TraceFlatShriekFiniteGeneratorHeavy
import Theorems.hex_88.hex_97.Thm_WeilConjectures_Etale_TraceFlat_shriekCompFiniteMap_transpose

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.shriekCompFiniteMap_stalkGenerator`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsSepClosed K] (u : Spec (.of K) ⟶ V)

set_option backward.isDefEq.respectTransparency.types false in
private lemma shriekStalkGenerator_pullback (G : SmallEtaleAbelianSheaf V) :
    shriekStalkGenerator (a ≫ f) (u ≫ (a ≫ f)) ⟨u, rfl⟩ G ≫
      (sheafFiberPullbackIso (a ≫ f) u).hom.app ((shriek (a ≫ f)).obj G) =
    (Scheme.pointSmallEtale u).sheafFiber.map
      (((shriekAdj (a ≫ f)).ofNatIsoRight (restrIsoPullback (a ≫ f))).unit.app G) := by
  let j := a ≫ f
  let H := (shriek j).obj G
  let η := (shriekAdj j).unit.app G
  let ψ := Scheme.pointSmallEtale u
  let ρ := (restrIsoPullback j).hom.app H
  let κ := (sheafFiberPullbackIso j u).hom.app H
  change (ψ.sheafFiber.map η ≫ etaleRestrPresheafStalk j (u ≫ j) ⟨u, rfl⟩ H.obj) ≫ κ =
    ψ.sheafFiber.map (η ≫ ρ)
  calc
    _ = ψ.sheafFiber.map η ≫ (etaleRestrPresheafStalk j (u ≫ j) ⟨u, rfl⟩ H.obj ≫ κ) :=
      Category.assoc _ _ _
    _ = ψ.sheafFiber.map η ≫ ψ.sheafFiber.map ρ :=
      congrArg (fun k ↦ ψ.sheafFiber.map η ≫ k) (etaleRestrPresheafStalk_pullback j u H)
    _ = _ := (ψ.sheafFiber.map_comp η ρ).symm

set_option backward.isDefEq.respectTransparency.types false in

/-- The comparison $(f\circ a)_!\to f_*a_!$ on stalk generators -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf V) :
    shriekStalkGenerator (a ≫ f) (u ≫ (a ≫ f)) ⟨u, rfl⟩ G ≫
      (Scheme.pointSmallEtale (u ≫ (a ≫ f))).sheafFiber.map ((shriekCompFiniteMap a f).app G) ≫
      (sheafFiberPullbackIso (a ≫ f) u).hom.app ((shriek a ⋙ smallEtalePushforward f).obj G) =
    (Scheme.pointSmallEtale u).sheafFiber.map ((shriekCompFiniteUnit a f).app G) := by
  let j := a ≫ f
  let ρ := (sheafFiberPullbackIso j u).hom
  let v := (shriekCompFiniteMap a f).app G
  let e := shriekStalkGenerator j (u ≫ j) ⟨u, rfl⟩ G
  let ψ := Scheme.pointSmallEtale u
  let η := ((shriekAdj j).ofNatIsoRight (restrIsoPullback j)).unit.app G
  have hρ : (Scheme.pointSmallEtale (u ≫ j)).sheafFiber.map v ≫ ρ.app _ =
      ρ.app _ ≫ ψ.sheafFiber.map ((smallEtalePullback j).map v) := ρ.naturality v
  calc
    _ = e ≫ ρ.app ((shriek j).obj G) ≫ ψ.sheafFiber.map ((smallEtalePullback j).map v) :=
      congrArg (fun k ↦ e ≫ k) hρ
    _ = (e ≫ ρ.app ((shriek j).obj G)) ≫ ψ.sheafFiber.map ((smallEtalePullback j).map v) :=
      (Category.assoc _ _ _).symm
    _ = ψ.sheafFiber.map η ≫ ψ.sheafFiber.map ((smallEtalePullback j).map v) :=
      congrArg (fun k ↦ k ≫ _) (shriekStalkGenerator_pullback a f u G)
    _ = ψ.sheafFiber.map (η ≫ (smallEtalePullback j).map v) := (Functor.map_comp _ _ _).symm
    _ = _ := congrArg ψ.sheafFiber.map (shriekCompFiniteMap_transpose a f G)

end WeilConjectures.Etale.TraceFlat
end

end

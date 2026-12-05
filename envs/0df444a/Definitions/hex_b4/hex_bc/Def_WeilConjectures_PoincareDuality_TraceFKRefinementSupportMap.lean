-- Prove2me | Definitions.hex_b4.hex_bc.Def_WeilConjectures_PoincareDuality_TraceFKRefinementSupportMap
-- name    : WeilConjectures_PoincareDuality_TraceFKRefinementSupportMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:10.995262+00:00
-- url     : https://prove2.me/theorems/b4bc5215-1118-5eec-bec4-1872decf5903
-- title:
--   The support map along a refinement
-- statement:
--   `refinementSupportPullIso`: $r^*j'_!F\cong j_!F$; `refinementSupportMap`: its adjoint $j'_!F\to r_*j_!F$, given in coordinates on stalks.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit
import Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The support map along a refinement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem append_stalk_coordinate {C : Type*} [Category* C] {A B C₀ D E : C}
    (u : A ⟶ B) (v : B ⟶ C₀) (m : C₀ ⟶ D) (n : B ⟶ E) (q : E ⟶ D) (e : A ⟶ E)
    (h₁ : v ≫ m = n ≫ q) (h₂ : u ≫ n = e) :
    (u ≫ v) ≫ m = e ≫ q := by
  rw [Category.assoc, h₁, ← Category.assoc, h₂]

set_option backward.isDefEq.respectTransparency.types false in

theorem stalkMap_pullback_adjoint {P Q : Scheme.{0}} (r : P ⟶ Q)
    {X : SmallEtaleAbelianSheaf Q} {G : SmallEtaleAbelianSheaf P}
    (e : (smallEtalePullback r).obj X ⟶ G) {K : Type} [Field K] [IsAlgClosed K]
    (w : Spec (.of K) ⟶ P) :
    (Scheme.pointSmallEtale (w ≫ r)).sheafFiber.map
        ((smallEtalePullbackPushforwardAdjunction r).unit.app X ≫ (smallEtalePushforward r).map e) ≫
      stalkMap r (w ≫ r) G ⟨w, rfl⟩ =
    (sheafFiberPullbackIso r w).hom.app X ≫ (Scheme.pointSmallEtale w).sheafFiber.map e := by
  let I := (Scheme.pointSmallEtale (w ≫ r)).sheafFiber (A := Ab.{1})
  let J := (Scheme.pointSmallEtale w).sheafFiber (A := Ab.{1})
  let η := (smallEtalePullbackPushforwardAdjunction r).unit.app X
  let P₀ := smallEtalePushforward r
  let q := stalkMap r (w ≫ r) G ⟨w, rfl⟩
  let q₀ := stalkMap r (w ≫ r) ((smallEtalePullback r).obj X) ⟨w, rfl⟩
  let b := (sheafFiberPullbackIso r w).hom.app X
  have h₁ : I.map (P₀.map e) ≫ q = q₀ ≫ J.map e :=
    CurveTrace.finiteStalkMap_naturality r (w ≫ r) e ⟨w, rfl⟩
  have h₂ : I.map η ≫ q₀ = b := unit_stalkMap r w X
  exact (congrArg (· ≫ q) (I.map_comp η (P₀.map e))).trans
    (append_stalk_coordinate (I.map η) (I.map (P₀.map e)) q q₀ (J.map e) b h₁ h₂)

variable {U P Q : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (F : SmallEtaleAbelianSheaf U)

/-- `r^* j'_! F ≅ j_! F`. -/
def refinementSupportPullIso :
    (smallEtalePullback r).obj ((shriek j').obj F) ≅ (shriek j).obj F :=
  (shriekCartesianIso j' r (𝟙 U) j h).app F ≪≫
    (shriek j).mapIso ((smallEtalePullbackId U).app F)

/-- The adjoint map `j'_! F ⟶ r_* j_! F`. -/
def refinementSupportMap :
    (shriek j').obj F ⟶ (smallEtalePushforward r).obj ((shriek j).obj F) :=
  (smallEtalePullbackPushforwardAdjunction r).unit.app ((shriek j').obj F) ≫
    (smallEtalePushforward r).map (refinementSupportPullIso j j' h F).hom

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementSupportMap_coordinate {K : Type} [Field K] [IsAlgClosed K]
    (w : Spec (.of K) ⟶ P) :
    (Scheme.pointSmallEtale (w ≫ r)).sheafFiber.map (refinementSupportMap j j' h F) ≫
      stalkMap r (w ≫ r) ((shriek j).obj F) ⟨w, rfl⟩ =
    (sheafFiberPullbackIso r w).hom.app ((shriek j').obj F) ≫
      (Scheme.pointSmallEtale w).sheafFiber.map (refinementSupportPullIso j j' h F).hom := by
  exact stalkMap_pullback_adjoint r (refinementSupportPullIso j j' h F).hom w

end WeilConjectures.PoincareDuality.TraceFK



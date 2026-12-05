-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:28.976972+00:00
-- url     : https://prove2.me/submissions/3d0fee5d-c09a-4126-8fb7-0cb59c36a613

import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap
import Theorems.hex_68.hex_08.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_muRestriction_comp
import Theorems.hex_fe.hex_70.Thm_WeilConjectures_Etale_restrIsoPullback_comp
import Theorems.hex_a9.hex_15.Thm_WeilConjectures_Etale_shriekAdj_counit_comp_app

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_forgetSupport_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale (restrIsoPullback_comp shriekAdj_counit_comp_app)

namespace WeilConjectures.CurveTrace.Nonreduced

private abbrev openRestrictionIso {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (n : ℕ) [IsIso (muRestriction j n)] : (restr j).obj (mu P n) ≅ mu U n :=
  (restrIsoPullback j).app (mu P n) ≪≫ asIso (muRestriction j n)

private lemma restrict_hom_assembly
    {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (α : F ⟶ G)
    {A B : C} (r : A ⟶ B) {U V W : D}
    (a : U ⟶ F.obj A) (b : G.obj A ⟶ V) (f : F.obj B ⟶ W)
    (g : G.obj B ⟶ W) (s : V ⟶ W)
    (h₁ : b ≫ s = G.map r ≫ g) (h₂ : f = α.app B ≫ g) :
    a ≫ α.app A ≫ b ≫ s = a ≫ F.map r ≫ f := by
  rw [h₁, ← α.naturality_assoc, h₂]

set_option backward.isDefEq.respectTransparency false in
private theorem restrIsoPullback_comp_app_q2 {W U P : Scheme.{0}}
    (u : W ⟶ U) [IsOpenImmersion u] (j : U ⟶ P) [IsOpenImmersion j]
    (M : SmallEtaleAbelianSheaf P) :
    (restrIsoPullback (u ≫ j)).hom.app M =
      ((restrCompIso u j).hom.app M ≫ (restr u).map ((restrIsoPullback j).hom.app M)) ≫
        (restrIsoPullback u).hom.app ((smallEtalePullback j).obj M) ≫
          (smallEtalePullbackComp u j).inv.app M := by
  have h := NatTrans.congr_app (restrIsoPullback_comp u j) M
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
private theorem openRestrictionIso_comp_hom {k : Type} [Field k] [IsAlgClosed k]
    {W U P : Scheme.{0}} (u : W ⟶ U) [IsOpenImmersion u]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction u n)] [IsIso (muRestriction (u ≫ j) n)] :
    (openRestrictionIso (u ≫ j) n).hom =
      (restrCompIso u j).hom.app (mu P n) ≫
        (restr u).map (openRestrictionIso j n).hom ≫ (openRestrictionIso u n).hom := by
  let A := (smallEtalePullback j).obj (mu P n)
  let r := muRestriction j n
  let a := (restrCompIso u j).hom.app (mu P n) ≫
    (restr u).map ((restrIsoPullback j).hom.app (mu P n))
  let β := (restrIsoPullback u).hom
  let c := (smallEtalePullbackComp u j).inv.app (mu P n)
  have hComp : (restrIsoPullback (u ≫ j)).hom.app (mu P n) =
      a ≫ β.app A ≫ c :=
    restrIsoPullback_comp_app_q2 u j (mu P n)
  have hmu : c ≫ muRestriction (u ≫ j) n =
      (smallEtalePullback u).map r ≫ muRestriction u n :=
    q2_muRestriction_comp j u p n hn
  calc
    _ = a ≫ β.app A ≫ c ≫ muRestriction (u ≫ j) n :=
      (show _ ≫ muRestriction (u ≫ j) n = _ from
        (congrArg (fun f ↦ f ≫ muRestriction (u ≫ j) n) hComp).trans
          (by simp only [Category.assoc]))
    _ = a ≫ (restr u).map r ≫ (openRestrictionIso u n).hom :=
      restrict_hom_assembly β r a c _ (muRestriction u n) _ hmu rfl
    _ = _ := by
      simp only [a, r, Category.assoc, Iso.trans_hom, Iso.app_hom, asIso_hom, Functor.map_comp]

private lemma inverse_of_three
    {C : Type*} [Category C] {A B D E : C}
    (e : A ≅ E) (a : A ≅ B) (b : B ≅ D) (c : D ≅ E)
    (h : e.hom = a.hom ≫ b.hom ≫ c.hom) :
    e.inv ≫ a.hom = c.inv ≫ b.inv := by
  apply (cancel_mono (b.hom ≫ c.hom)).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [← h, e.inv_hom_id]

private theorem counit_compose
    {C D E : Type*} [Category C] [Category D] [Category E]
    (R : D ⥤ C) (L : C ⥤ D) (J : D ⥤ E) (K : C ⥤ E)
    (ε : R ⋙ L ⟶ 𝟭 D) (κ : K ⟶ L ⋙ J)
    {U A : C} {M N : D} {P : E}
    (e : U ⟶ A) (a : A ⟶ R.obj M) (b : N ⟶ M) (c : U ⟶ R.obj N)
    (fst : K.obj A ⟶ P) (snd : J.obj M ⟶ P)
    (h₁ : e ≫ a = c ≫ R.map b)
    (h₂ : fst = κ.app A ≫ J.map (L.map a) ≫ J.map (ε.app M) ≫ snd) :
    K.map e ≫ fst = (κ.app U ≫ J.map (L.map c ≫ ε.app N)) ≫ J.map b ≫ snd := by
  rw [h₂, reassoc_of% (κ.naturality e)]
  change κ.app U ≫ J.map (L.map e) ≫ J.map (L.map a) ≫ J.map (ε.app M) ≫ snd = _
  rw [← J.map_comp_assoc, ← L.map_comp, h₁, L.map_comp, J.map_comp_assoc,
    ← J.map_comp_assoc (L.map (R.map b))]
  have hN : L.map (R.map b) ≫ ε.app M = ε.app N ≫ b := ε.naturality b
  rw [hN, J.map_comp_assoc, J.map_comp]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in

/-- Forgetting supports along a composite of open immersions -/
theorem _root_.solution {k : Type} [Field k] [IsAlgClosed k]
    {W U P : Scheme.{0}} (u : W ⟶ U) [IsOpenImmersion u]
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    [IsIso (muRestriction j n)] [IsIso (muRestriction u n)] [IsIso (muRestriction (u ≫ j) n)]
    (z : HcTwo (u ≫ j) n) :
    forgetSupport j n (Sheaf.H.map (q2OpenSheafMap u j n) 2 z) =
      forgetSupport (u ≫ j) n z := by
  let E := openRestrictionIso (u ≫ j) n
  let a := (restrCompIso u j).app (mu P n)
  let b := (restr u).mapIso (openRestrictionIso j n)
  let c := openRestrictionIso u n
  have hi : E.inv ≫ a.hom = c.inv ≫ b.inv :=
    inverse_of_three E a b c (openRestrictionIso_comp_hom u j p n hn)
  let f := q2OpenSheafMap u j n
  let g := (shriek j).map (openRestrictionIso j n).inv ≫ (shriekAdj j).counit.app (mu P n)
  let t := (shriek (u ≫ j)).map E.inv ≫ (shriekAdj (u ≫ j)).counit.app (mu P n)
  have ht : t = f ≫ g :=
    counit_compose (restr u) (shriek u) (shriek j) (shriek (u ≫ j))
      (shriekAdj u).counit (shriekCompIso u j).hom E.inv a.hom (openRestrictionIso j n).inv
      c.inv ((shriekAdj (u ≫ j)).counit.app (mu P n)) ((shriekAdj j).counit.app (mu P n))
      hi (shriekAdj_counit_comp_app u j (mu P n))
  change Sheaf.H.map g 2 (Sheaf.H.map f 2 z) = Sheaf.H.map t 2 z
  exact (Sheaf.H.map_comp_apply (n := 2) f g z).symm.trans
    (congrArg (fun arrow ↦ Sheaf.H.map arrow 2 z) ht).symm

end WeilConjectures.CurveTrace.Nonreduced
end

end

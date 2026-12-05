-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.componentIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T10:23:29.090513+00:00
-- url     : https://prove2.me/submissions/d0a19d95-dc9a-496f-8663-2a88423c1e53

import Mathlib
import Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
import Theorems.hex_9f.hex_e0.Thm_WeilConjectures_Etale_TraceFlat_stalkMap_comp
import Theorems.hex_fc.hex_01.Thm_WeilConjectures_Etale_TraceFlat_unit_traceComponent
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.componentIso_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

variable {X X' X'' Y Y' Y'' : Scheme.{0}} {f : Y ⟶ X} {f' : Y' ⟶ X'} {f'' : Y'' ⟶ X''}
  {g₂ : X' ⟶ X} {g₂' : Y' ⟶ Y} {g₁ : X'' ⟶ X'} {g₁' : Y'' ⟶ Y'}
  (h₂ : IsPullback g₂' f' f g₂) (h₁ : IsPullback g₁' f'' f' g₁)

section
variable {A B C : Scheme.{0}} (p : A ⟶ B) (q : B ⟶ C)

theorem unit_pullbackComp (c : SmallEtaleAbelianSheaf C) :
    (smallEtalePullbackPushforwardAdjunction q).unit.app c ≫
      (smallEtalePushforward q).map ((smallEtalePullbackPushforwardAdjunction p).unit.app
        ((smallEtalePullback q).obj c)) ≫
      (smallEtalePushforwardComp p q).hom.app _ =
    (smallEtalePullbackPushforwardAdjunction (p ≫ q)).unit.app c ≫
      (smallEtalePushforward (p ≫ q)).map ((smallEtalePullbackComp p q).hom.app c) := by
  have k := unit_conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
    (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
    (smallEtalePullbackComp p q).hom c
  have e : conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
      (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
      (smallEtalePullbackComp p q).hom = (smallEtalePushforwardComp p q).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [e, Adjunction.comp_unit_app, Category.assoc] at k
  exact k
end

end WeilConjectures.Etale
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

private theorem inverse_of_unit_projection {D : Type*} [Category* D] {A B C : D}
    (e : B ≅ A) (η : A ⟶ C) (p : C ⟶ B) (h : η ≫ (p ≫ e.hom) = 𝟙 A) :
    η ≫ p = e.inv :=
  (cancel_mono e.hom).1 ((Category.assoc η p e.hom).trans (h.trans e.inv_hom_id.symm))

private theorem map_unit_chain {D E : Type*} [Category* D] [Category* E] (S : D ⥤ E)
    {A B B' C D₀ : D} {a : A ⟶ B} {b : B ⟶ B'} {c : B' ⟶ C}
    {d : A ⟶ D₀} {e : D₀ ⟶ C} (h : a ≫ b ≫ c = d ≫ e) :
    S.map a ≫ S.map b ≫ S.map c = S.map d ≫ S.map e := by
  simp only [← Functor.map_comp, h]

private theorem paste_stalk_units {D : Type*} [Category* D] {A B B' C C' E E' F F' : D}
    {η : A ⟶ B} {η' : A ⟶ F} {μ : F ⟶ F'} {a : B ⟶ B'} {p : F' ⟶ B'}
    {m : B ⟶ C} {m' : B' ⟶ C'} {b : C ⟶ C'}
    {q : F ⟶ E} {q' : F' ⟶ E'} {r : E ⟶ E'} {n : E' ⟶ C'}
    {e : A ⟶ C} {e' : A ⟶ E} {e'' : E ⟶ C'}
    (h₀ : η ≫ m = e) (h₁ : η' ≫ μ ≫ p = η ≫ a)
    (h₂ : a ≫ m' = m ≫ b) (h₃ : p ≫ m' = q' ≫ n)
    (h₄ : μ ≫ q' = q ≫ r) (h₅ : η' ≫ q = e') (h₆ : r ≫ n = e'') :
    e ≫ b = e' ≫ e'' := by
  calc
    _ = η ≫ m ≫ b := by rw [← h₀, Category.assoc]
    _ = (η ≫ a) ≫ m' := by rw [← h₂, Category.assoc]
    _ = η' ≫ μ ≫ q' ≫ n := by rw [← h₁]; simp only [Category.assoc, h₃]
    _ = η' ≫ q ≫ r ≫ n := by rw [reassoc_of% h₄]
    _ = _ := by rw [h₆, ← Category.assoc, h₅]

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction
local notation "pt" => Scheme.pointSmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Stalk components of pullbacks are compatible with composition -/
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z)
    (t : FibPt (f ≫ g) s) (F : SmallEtaleAbelianSheaf Z) :
    let u : FibPt g s := ⟨t.val ≫ f, (Category.assoc _ _ _).trans t.property⟩
    (componentIso (f ≫ g) s F t).inv ≫
      (pt t.val).sheafFiber.map ((smallEtalePullbackComp f g).hom.app F) =
    (componentIso g s F u).inv ≫ (sheafFiberPullbackIso f t.val).hom.app ((PB g).obj F) := by
  intro u
  let w : FibPt f u.val := ⟨t.val, rfl⟩
  let H := (PB g).obj F
  let G := (PB f).obj H
  let G₀ := (PB (f ≫ g)).obj F
  let S := (pt s).sheafFiber (A := Ab.{1})
  let T := (pt t.val).sheafFiber (A := Ab.{1})
  let R := (pt u.val).sheafFiber (A := Ab.{1})
  let α : G₀ ⟶ G := (smallEtalePullbackComp f g).hom.app F
  let η := (adj (f ≫ g)).unit.app F
  let ηg := (adj g).unit.app F
  let ηf := (adj f).unit.app H
  let m := stalkMap (f ≫ g) s G₀ t
  let m' := stalkMap (f ≫ g) s G t
  let q := stalkMap g s H u
  let q' := stalkMap g s ((PF f).obj G) u
  let n := stalkMap f u.val G w
  let p := (smallEtalePushforwardComp f g).hom.app G
  have h₀ : S.map η ≫ m = (componentIso (f ≫ g) s F t).inv :=
    inverse_of_unit_projection _ _ _ (unit_traceComponent (f ≫ g) s F t)
  have h₁ : S.map ηg ≫ S.map ((PF g).map ηf) ≫ S.map p =
      S.map η ≫ S.map ((PF (f ≫ g)).map α) :=
    map_unit_chain S (unit_pullbackComp f g F)
  have h₂ : S.map ((PF (f ≫ g)).map α) ≫ m' = m ≫ T.map α :=
    CurveTrace.finiteStalkMap_naturality (f ≫ g) s α t
  have h₃ : S.map p ≫ m' = q' ≫ n := stalkMap_comp f g s t G
  have h₄ : S.map ((PF g).map ηf) ≫ q' = q ≫ R.map ηf :=
    CurveTrace.finiteStalkMap_naturality g s ηf u
  have h₅ : S.map ηg ≫ q = (componentIso g s F u).inv :=
    inverse_of_unit_projection _ _ _ (unit_traceComponent g s F u)
  have h₆ : R.map ηf ≫ n = (sheafFiberPullbackIso f t.val).hom.app H :=
    unit_stalkMap f t.val H
  exact paste_stalk_units h₀ h₁ h₂ h₃ h₄ h₅ h₆

end WeilConjectures.Etale.TraceFlat
end

end

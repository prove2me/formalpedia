-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.finiteLeray_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:49.398826+00:00
-- url     : https://prove2.me/submissions/93ad70fa-6099-4cb0-b78a-733d423b2318

import Mathlib
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.finiteLeray_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open FiniteFields.Etale WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward
local notation "adj" => smallEtalePullbackPushforwardAdjunction

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency.types false in
private theorem finiteLeray_counit_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (G : SmallEtaleAbelianSheaf X) :
    (PB (f ≫ g)).map ((smallEtalePushforwardComp f g).hom.app G) ≫
      (adj (f ≫ g)).counit.app G =
    (smallEtalePullbackComp f g).hom.app ((PF g).obj ((PF f).obj G)) ≫
      (PB f).map ((adj g).counit.app ((PF f).obj G)) ≫ (adj f).counit.app G := by
  let a := (adj g).comp (adj f)
  let b := adj (f ≫ g)
  let e := smallEtalePullbackComp f g
  have hc : conjugateEquiv a b e.hom = (smallEtalePushforwardComp f g).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  have h := conjugateEquiv_counit a b e.hom G
  rw [hc] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
private theorem finiteLeray_Ext_naturality {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {A B : SmallEtaleAbelianSheaf Z} {n : ℕ} (z : Ext A B n) :
    let e := smallEtalePullbackComp f g
    (z.mapExactFunctor (PB (f ≫ g))).comp (Ext.mk₀ (e.hom.app B)) (add_zero n) =
      (Ext.mk₀ (e.hom.app A)).comp (z.mapExactFunctor (PB g ⋙ PB f)) (zero_add n) := by
  intro e
  have hz := mapExactFunctor_natIso (PB (f ≫ g)) (PB g ⋙ PB f) e z
  have hh := congrArg (fun x ↦ (Ext.mk₀ (e.hom.app A)).comp x (zero_add n)) hz
  simpa only [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id_app, Ext.mk₀_id_comp] using hh

set_option backward.isDefEq.respectTransparency.types false in

/-- Cohomology along composite finite maps -/
theorem _root_.solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsFinite f] [IsFinite g] (G : SmallEtaleAbelianSheaf X) (n : ℕ)
    (z : ((PF g).obj ((PF f).obj G)).H n) :
    HFiniteEquiv (f ≫ g) G n
        (Sheaf.H.map ((smallEtalePushforwardComp f g).hom.app G) n z) =
      HFiniteEquiv f G n (HFiniteEquiv g ((PF f).obj G) n z) := by
  let ℤ₀ := AddCommGrpCat.of (ULift.{1, 0} ℤ)
  let L := PB (f ≫ g)
  let e := smallEtalePullbackComp f g
  let a := (constIso (f ≫ g) ℤ₀).inv
  let b := (constIso f ℤ₀).inv
  let c := (constIso g ℤ₀).inv
  let q := (smallEtalePushforwardComp f g).hom.app G
  let ε := (adj (f ≫ g)).counit.app G
  let εg := (adj g).counit.app ((PF f).obj G)
  let εf := (adj f).counit.app G
  let x := e.hom.app ((PF g).obj ((PF f).obj G))
  let y := e.hom.app (const Z ℤ₀)
  have h₁ : L.map q ≫ ε = x ≫ (PB f).map εg ≫ εf :=
    finiteLeray_counit_comp f g G
  have h₂ : a ≫ y = b ≫ (PB f).map c := constIso_comp_inv g f ℤ₀
  have h₃ := finiteLeray_Ext_naturality f g z
  change (Ext.mk₀ a).comp
      (((z.comp (Ext.mk₀ q) (add_zero n)).mapExactFunctor L).comp (Ext.mk₀ ε) (add_zero n))
      (zero_add n) =
    (Ext.mk₀ b).comp
      ((((Ext.mk₀ c).comp ((z.mapExactFunctor (PB g)).comp (Ext.mk₀ εg) (add_zero n))
        (zero_add n)).mapExactFunctor (PB f)).comp (Ext.mk₀ εf) (add_zero n)) (zero_add n)
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [← mapExactFunctor_functor_comp (PB g) (PB f) z]
  rw [Ext.comp_assoc_of_third_deg_zero (z.mapExactFunctor L) (Ext.mk₀ (L.map q)),
    Ext.mk₀_comp_mk₀, h₁, ← Ext.mk₀_comp_mk₀ x ((PB f).map εg ≫ εf),
    ← Ext.comp_assoc_of_third_deg_zero (z.mapExactFunctor L) (Ext.mk₀ x), h₃]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    Ext.mk₀_comp_mk₀]
  exact congrArg (fun a ↦ (Ext.mk₀ a).comp
    ((z.mapExactFunctor (PB g ⋙ PB f)).comp (Ext.mk₀ ((PB f).map εg ≫ εf)) (add_zero n))
    (zero_add n)) h₂

end WeilConjectures.PoincareDuality.TraceFK
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.fibreWeight_comp_of_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:39.969215+00:00
-- url     : https://prove2.me/submissions/5557a7b5-2f2e-4d2d-8fbf-ccdd713fc86f

import Mathlib
import Definitions.hex_73.hex_62.Def_WeilConjectures_Etale_TraceFlatChangeHeavy
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_affine_tower

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.fibreWeight_comp_of_coordinates`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

theorem fibreWeight_transport {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    [IsFinite f] [IsFinite f'] {i : X' ⟶ X} {v : Y' ⟶ Y}
    (h : IsPullback i f' f v) {K : Type} [Field K] [IsAlgClosed K]
    (r : Spec (.of K) ⟶ Y') (s : Spec (.of K) ⟶ Y)
    (hs : r ≫ v = s) (t : FibPt f' r) (w : FibPt f s)
    (hw : t.val ≫ i = w.val) :
    fibreWeight f' r t = fibreWeight f s w := by
  subst s
  exact (fibreWeight_baseChange f f' r h t).trans
    (congrArg (fibreWeight f (r ≫ v)) (Subtype.ext hw))

end WeilConjectures.Etale.TraceFlat
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {K R S : Type} [Field K] [IsAlgClosed K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
  [Algebra R K] [IsScalarTower K R K]
  [Module.Finite K R] [Module.Finite K S] [Module.Finite R S] [Module.Flat R S]

local notation "fA" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "gA" => Spec.map (CommRingCat.ofHom (algebraMap K R))
local notation "cA" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "aA" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "one" => 𝟙 (Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre weights multiply for a finite tower over an algebraically closed field, in coordinates -/
theorem _root_.solution {X Y : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of K)) [IsFinite f] [IsFinite g]
    (ex : X ≅ Spec (.of S)) (ey : Y ≅ Spec (.of R))
    (hf : ex.hom ≫ fA = f ≫ ey.hom) (hg : ey.hom ≫ gA = g)
    (hc : ex.hom ≫ cA = f ≫ g)
    (t : FibPt g one) (w : FibPt f t.val) (ht : t.val ≫ ey.hom = aA) :
    fibreWeight (f ≫ g) one ⟨w.val,
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g) w.property).trans t.property)⟩ =
      fibreWeight g one t * fibreWeight f t.val w := by
  let : IsFinite fA := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  let : IsFinite gA := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  let : IsFinite cA := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  have hb : (w.val ≫ ex.hom) ≫ fA = aA := by
    rw [Category.assoc, hf, ← Category.assoc, w.property, ht]
  let wa : FibPt fA aA := ⟨w.val ≫ ex.hom, hb⟩
  have ha : aA ≫ gA = one := by
    rw [← ht, Category.assoc, hg]
    exact t.property
  let ta : FibPt gA one := ⟨aA, ha⟩
  have hc' : (w.val ≫ ex.hom) ≫ cA = one := by
    rw [Category.assoc, hc, ← Category.assoc, w.property]
    exact t.property
  let ca : FibPt cA one := ⟨w.val ≫ ex.hom, hc'⟩
  have hg' : ey.inv ≫ g = gA := by rw [← hg, Iso.inv_hom_id_assoc]
  have hf' : ex.inv ≫ f = fA ≫ ey.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← hf, Iso.inv_hom_id_assoc]
  have hcc : ex.inv ≫ (f ≫ g) = cA := by rw [← hc, Iso.inv_hom_id_assoc]
  have sqG : IsPullback ey.inv gA g one :=
    IsPullback.of_horiz_isIso ⟨hg'.trans (Category.comp_id _).symm⟩
  have sqF : IsPullback ex.inv fA f ey.inv := IsPullback.of_horiz_isIso ⟨hf'⟩
  have sqC : IsPullback ex.inv cA (f ≫ g) one :=
    IsPullback.of_horiz_isIso ⟨hcc.trans (Category.comp_id _).symm⟩
  have hta : ta.val ≫ ey.inv = t.val := by
    change aA ≫ ey.inv = t.val
    rw [← ht, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hwa : wa.val ≫ ex.inv = w.val := by
    change (w.val ≫ ex.hom) ≫ ex.inv = w.val
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have wg := fibreWeight_transport sqG one one (Category.comp_id _) ta t hta
  have wf := fibreWeight_transport sqF aA t.val hta wa w hwa
  have wc := fibreWeight_transport sqC one one (Category.comp_id _) ca
    ⟨w.val, (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g) w.property).trans t.property)⟩ hwa
  exact wc.symm.trans ((fibreWeight_affine_tower wa).trans (congrArg₂ (· * ·) wg wf))

end WeilConjectures.Etale.TraceFlat
end

end

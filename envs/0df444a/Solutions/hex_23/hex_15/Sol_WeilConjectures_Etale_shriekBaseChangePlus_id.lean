-- Prove2me | solution 1 for WeilConjectures.Etale.shriekBaseChangePlus_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:02:01.353581+00:00
-- url     : https://prove2.me/submissions/95e084d8-9811-4be3-90a2-fe853abc6769

import Mathlib
import Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
import Theorems.hex_80.hex_43.Thm_WeilConjectures_Etale_shriekBaseChangePlus_hom_eq
import Theorems.hex_59.hex_dc.Thm_WeilConjectures_Etale_shriekCartesianIso_id
import Theorems.hex_73.hex_3a.Thm_WeilConjectures_Etale_shriekIdPlus_hom_app_quotient
import Theorems.hex_95.hex_ce.Thm_WeilConjectures_Homological_plusSquareIso_hom_app_quotient

attribute [local instance] WeilConjectures.Etale.o3bc5gaShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekBaseChangePlus_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Additivity (pullFactors)
open WeilConjectures.Etale.DerivedPushCocycle (mapHomotopyCategoryPlus_map_quotient)
open WeilConjectures.Homological (plusSquareIso_hom_app_quotient)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PB" => smallEtalePullback

section Lecture

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Base change of $j_!$ for the identity square is normalized on $D^+$ -/
theorem _root_.solution {X X' : Scheme.{0}} (vX : X' ⟶ X) (h : IsPullback vX (𝟙 X') (𝟙 X) vX)
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (shriekBaseChangePlus h).hom.app K ≫ (shriekIdPlus X').hom.app ((pullPlus (PB vX)).obj K) =
      (pullPlus (PB vX)).map ((shriekIdPlus X).hom.app K) := by
  have key : (shriekBaseChangePlus h).hom ≫
      Functor.whiskerLeft (pullPlus (PB vX)) (shriekIdPlus X').hom ≫ (Functor.rightUnitor _).hom =
      Functor.whiskerRight (shriekIdPlus X).hom (pullPlus (PB vX)) ≫ (Functor.leftUnitor _).hom := by
    refine Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _)
      (fun J ↦ ?_)
    obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective J
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app, Functor.comp_obj]
    erw [Category.comp_id, Category.comp_id]
    rw [← cancel_epi ((pullPlus (PB vX)).map ((pullFactors (shriek (𝟙 X))).inv.app
      ((HomotopyCategory.Plus.quotient _).obj L))), shriekBaseChangePlus_hom_eq]
    have r := plusSquareIso_hom_app_quotient (shriekCartesianIso (𝟙 X) vX vX (𝟙 X') h) L
    have nId : (pullPlus (shriek (𝟙 X'))).map ((pullFactors (PB vX)).inv.app
        ((HomotopyCategory.Plus.quotient _).obj L)) ≫ (shriekIdPlus X').hom.app ((pullPlus (PB vX)).obj
          (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj L))) =
        (shriekIdPlus X').hom.app _ ≫ (pullFactors (PB vX)).inv.app
          ((HomotopyCategory.Plus.quotient _).obj L) :=
      (shriekIdPlus X').hom.naturality _
    have a1 := shriekIdPlus_hom_app_quotient ((PB vX).mapCochainComplexPlus.obj L)
    have a0 := shriekIdPlus_hom_app_quotient L
    have nP := (pullFactors (PB vX)).hom.naturality ((HomotopyCategory.Plus.quotient _).map
      (X := (shriek (𝟙 X)).mapCochainComplexPlus.obj L) (Y := L)
      (ObjectProperty.homMk ((NatTrans.mapHomologicalComplex (shriekIdIso X).hom
        (ComplexShape.up ℤ)).app L.obj)))
    simp only [Functor.comp_map] at nP
    rw [mapHomotopyCategoryPlus_map_quotient] at nP
    have nP' := (Iso.eq_comp_inv ((pullFactors (PB vX)).app
      ((HomotopyCategory.Plus.quotient _).obj L))).2 nP
    erw [reassoc_of% r]
    rw [nId]
    erw [reassoc_of% a1, Iso.inv_hom_id_app_assoc, ← Functor.map_comp, a0, Iso.inv_hom_id_app_assoc, nP']
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    congr 1
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 2
    ext n : 2
    exact shriekCartesianIso_id vX h (L.obj.X n)
  have := congr_app key K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app] at this
  erw [Category.comp_id, Category.comp_id] at this
  exact this

end Lecture

end WeilConjectures.Etale
end

end

-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.mapExactFunctor_extMk
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:27.038362+00:00
-- url     : https://prove2.me/submissions/0d7bd45b-5df5-4926-aa5f-537c2a772ed4

import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Theorems.hex_30.hex_f0.Thm_WeilConjectures_TraceFormula_Proj_map_eCl
import Theorems.hex_be.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_psiZ_comm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.mapExactFunctor_extMk`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian CochainComplex HomComplex DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

universe w w' u u' v v'

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

section Extend

variable {ι ι' : Type*}
  {c : ComplexShape ι}
  {K : HomologicalComplex C c}
  {L : HomologicalComplex D c}
  (ψ : (G.mapHomologicalComplex c).obj K ⟶ L)

end Extend

section ExtMk

variable {Y : C} (R : InjectiveResolution Y) (R' : InjectiveResolution (G.obj Y))
  (ψ : (G.mapHomologicalComplex _).obj R.cocomplex ⟶ R'.cocomplex)
  (hψ : G.map (R.ι.f 0) ≫ ψ.f 0 = R'.ι.f 0)

omit [HasDerivedCategory C] [HasDerivedCategory D] in
include hψ in
/-- Exact functors on Ext classes given by resolutions -/
theorem _root_.solution [HasExt.{w} C] [HasExt.{w'} D] {X : C} {n : ℕ}
    (c : X ⟶ R.cocomplex.X n) (m : ℕ) (hm : n + 1 = m) (hc : c ≫ R.cocomplex.d n m = 0) :
    (R.extMk c m hm hc).mapExactFunctor G =
      R'.extMk (G.map c ≫ ψ.f n) m hm (by
        rw [Category.assoc]
        erw [ψ.comm n m]
        rw [Functor.mapHomologicalComplex_obj_d, ← G.map_comp_assoc, hc, G.map_zero,
          zero_comp]) := by
  let _ := HasDerivedCategory.standard C
  let _ := HasDerivedCategory.standard D
  apply Ext.ext
  rw [Ext.mapExactFunctor_hom, InjectiveResolution.extMk_hom, InjectiveResolution.extMk_hom]
  have key := map_eCl G R.ι' R'.ι' (ψZ G R R' ψ) (WeilConjectures.TraceFormula.Proj.psiZ_comm G R R' ψ hψ)
    (Cocycle.equivHomShift.symm
      (Cocycle.fromSingleMk (c ≫ (R.cochainComplexXIso n n rfl).inv) (zero_add _) m (by lia)
        (by simp [InjectiveResolution.cochainComplex_d _ _ _ n m rfl rfl, reassoc_of% hc])))
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at key
  refine (Eq.trans ?_ key).trans ?_
  · rfl
  show eCl R'.ι' _ = eCl R'.ι' _
  congr 1
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Cocycle.equivHomShift_symm_apply, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    Cocycle.homOf_f,
    Cocycle.rightShift_coe, Cocycle.fromSingleMk_coe]
  rw [Cochain.rightShift_v _ _ _ _ 0 0 _ (n : ℤ) (by simp),
    Cochain.rightShift_v _ _ _ _ 0 0 _ (n : ℤ) (by simp), Cochain.fromSingleMk_v,
    Cochain.fromSingleMk_v]
  erw [Category.id_comp, CochainComplex.shiftFunctor_map_f',
    extendMapG_f G _ ψ (i := n) (i' := 0 + (n : ℤ)) (by simp)]
  simp [CochainComplex.singleFunctor, CochainComplex.singleFunctors,
    InjectiveResolution.cochainComplexXIso, HomologicalComplex.extendXIso,
    HomologicalComplex.extend.XIso, CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, eqToHom_map]
  simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  exact Category.id_comp _

end ExtMk

end WeilConjectures.TraceFormula.Proj
end

end

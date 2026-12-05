-- Prove2me | solution 1 for WeilConjectures.Homological.singleObjHomologySelfIso_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:33:18.374613+00:00
-- url     : https://prove2.me/submissions/04077a57-424b-46b3-b8fe-3e3c90883aaf

import Mathlib
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_c6.hex_65.Def_AlgebraicCurve_Repartitions
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.singleObjHomologySelfIso_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex


namespace WeilConjectures.Homological

variable {C : Type*} [Category* C] [Abelian C]

/-- The identification $H^nS_n\cong\mathrm{id}$ commutes with shifts on cochain complexes -/
theorem _root_.solution (n : ℤ) (W : C) :
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map
        (((CochainComplex.singleFunctors C).shiftIso 1 n (n + 1) (by omega)).hom.app W) ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) n W).hom =
    ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n (n + 1) (by omega)).hom.app
        ((HomologicalComplex.single C (ComplexShape.up ℤ) (n + 1)).obj W) ≫
      (singleObjHomologySelfIso (ComplexShape.up ℤ) (n + 1) W).hom := by
  let K : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) (n + 1)).obj W
  rw [← cancel_epi (((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 n (n + 1)
    (by omega)).inv.app K), Iso.inv_hom_id_app_assoc]
  rw [← cancel_epi (K.homologyπ (n + 1))]
  have hl := CochainComplex.liftCycles_shift_homologyπ K
    (K.iCycles (n + 1) ≫ (CochainComplex.shiftFunctorObjXIso K 1 n (n + 1) (by omega)).inv) (n + 1)
    (by simp) (by simp [K]) (n + 1) (by omega) (n + 2) (by simp; omega)
  have e1 : K.liftCycles (K.iCycles (n + 1) ≫ (CochainComplex.shiftFunctorObjXIso K 1 n (n + 1) (by omega)).inv ≫
      (CochainComplex.shiftFunctorObjXIso K 1 n (n + 1) (by omega)).hom) (n + 2) (by simp; omega)
      (by simp [K]) = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles (n + 1))]; simp
  simp only [Category.assoc, e1, Category.id_comp] at hl
  rw [reassoc_of% hl.symm]
  rw [HomologicalComplex.homologyFunctor_map, homologyπ_naturality_assoc]
  erw [homologyπ_singleObjHomologySelfIso_hom, homologyπ_singleObjHomologySelfIso_hom]
  rw [singleObjCyclesSelfIso_hom, singleObjCyclesSelfIso_hom]
  erw [cyclesMap_i_assoc, liftCycles_i_assoc]
  simp only [Category.assoc]
  congr 1
  simp [CochainComplex.shiftFunctorObjXIso, singleObjXSelf, singleObjXIsoOfEq, CochainComplex.singleFunctors]

end WeilConjectures.Homological
end

end

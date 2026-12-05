-- Prove2me | solution 1 for WeilConjectures.Homological.exactPlusSingleNatIso_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:24.232663+00:00
-- url     : https://prove2.me/submissions/f67ea091-7566-4b68-ac7d-c131defe611a

import Mathlib
import Theorems.hex_bc.hex_7d.Thm_WeilConjectures_Homological_exactPlusSingleNatIso_hom_iota
import Theorems.hex_76.hex_dc.Thm_WeilConjectures_Homological_mapDerivedCategorySingleFunctor_shift
import Theorems.hex_77.hex_a0.Thm_WeilConjectures_Homological_plusSingle_shiftIso_hom_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Homological.exactPlusSingleNatIso_shift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

open WeilConjectures.TraceFormula.Additivity (pullPlus pullPlusιIso)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso)


namespace WeilConjectures.Homological

section Complexes

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]


end Complexes

section Derived

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


end Derived

section Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]


/-- $\varphi^+(X[-a])\cong(\varphi X)[-a]$ commutes with shifts -/
theorem _root_.solution (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (n a a' : ℤ) (h : n + a = a') (X : A) :
    (pullPlus φ).map (((DerivedCategory.Plus.singleFunctors A).shiftIso n a a' h).hom.app X) ≫
        (exactPlusSingleNatIso φ a).hom.app X =
      ((pullPlus φ).commShiftIso n).hom.app ((DerivedCategory.Plus.singleFunctor A a').obj X) ≫
        ((exactPlusSingleNatIso φ a').hom.app X)⟦n⟧' ≫
        ((DerivedCategory.Plus.singleFunctors B).shiftIso n a a' h).hom.app (φ.obj X) := by
  apply (ObjectProperty.fullyFaithfulι _).map_injective
  have e := NatTrans.shift_app_comm (pullPlusιIso φ).hom n ((DerivedCategory.Plus.singleFunctor A a').obj X)
  simp only [Functor.commShiftIso_comp_hom_app, ObjectProperty.liftCompιIso, Iso.refl_hom,
    NatTrans.id_app] at e
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at e
  have lA := plusSingle_shiftIso_hom_app (A := A) n a a' h X
  have lB := plusSingle_shiftIso_hom_app (A := B) n a a' h (φ.obj X)
  have nι := (DerivedCategory.Plus.ι.commShiftIso n).hom.naturality
    ((exactPlusSingleNatIso φ a').hom.app X)
  simp only [Functor.comp_map] at nι
  have hD := mapDerivedCategorySingleFunctor_shift φ n a a' h X
  simp only [Functor.map_comp]
  change φ.mapDerivedCategory.map (DerivedCategory.Plus.ι.map
      (((DerivedCategory.Plus.singleFunctors A).shiftIso n a a' h).hom.app X)) ≫
    DerivedCategory.Plus.ι.map ((exactPlusSingleNatIso φ a).hom.app X) =
    DerivedCategory.Plus.ι.map (((pullPlus φ).commShiftIso n).hom.app
        ((DerivedCategory.Plus.singleFunctor A a').obj X)) ≫
      DerivedCategory.Plus.ι.map ((shiftFunctor (DerivedCategory.Plus B) n).map
        ((exactPlusSingleNatIso φ a').hom.app X)) ≫
      DerivedCategory.Plus.ι.map
        (((DerivedCategory.Plus.singleFunctors B).shiftIso n a a' h).hom.app (φ.obj X))
  rw [lA, lB, WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota, Functor.map_comp, Category.assoc]
  erw [hD, reassoc_of% nι, reassoc_of% e]
  rw [WeilConjectures.Homological.exactPlusSingleNatIso_hom_iota]
  rfl

end Plus

end WeilConjectures.Homological
end

end

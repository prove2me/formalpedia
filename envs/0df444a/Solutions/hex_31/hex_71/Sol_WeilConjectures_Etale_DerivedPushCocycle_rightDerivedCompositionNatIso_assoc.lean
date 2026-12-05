-- Prove2me | solution 1 for WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_assoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:12.590836+00:00
-- url     : https://prove2.me/submissions/84425519-1e63-43ed-bc45-1fc2cb5e3930

import Mathlib
import Theorems.hex_02.hex_f1.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlusCompIso_inv_app_quotient
import Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
import Theorems.hex_61.hex_c4.Thm_WeilConjectures_Etale_DerivedPushCocycle_qh_quotient_map_congr
import Theorems.hex_e0.hex_90.Thm_WeilConjectures_Etale_DerivedPushCocycle_rightDerivedCompositionNatIso_fac_app
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DerivedPushCocycle.rightDerivedCompositionNatIso_assoc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.DerivedPushCocycle

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

variable [EnoughInjectives A] [EnoughInjectives B]

/-- Associativity of the composition isomorphisms of right derived functors -/
theorem _root_.solution [EnoughInjectives C] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [F.Additive] [G.Additive] [H.Additive] [F.PreservesInjectiveObjects]
    [G.PreservesInjectiveObjects] [(F ⋙ G).PreservesInjectiveObjects] :
    (rightDerivedCompositionNatIso (F ⋙ G) H).hom ≫
        Functor.whiskerRight (rightDerivedCompositionNatIso F G).hom H.rightDerivedFunctorPlus ≫
          (Functor.associator _ _ _).hom =
      (rightDerivedCompositionNatIso F (G ⋙ H)).hom ≫
        Functor.whiskerLeft F.rightDerivedFunctorPlus (rightDerivedCompositionNatIso G H).hom := by
  apply Functor.rightDerived_ext ((F ⋙ G) ⋙ H).rightDerivedFunctorPlus ((F ⋙ G) ⋙ H).rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A)
  refine NatTrans.ext (funext fun K => ?_)
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id]
  rw [rightDerivedCompositionNatIso_fac_app_assoc (F ⋙ G) H, ← H.rightDerivedFunctorPlus.map_comp,
    rightDerivedCompositionNatIso_fac_app F G, H.rightDerivedFunctorPlus.map_comp,
    H.rightDerivedFunctorPlus.map_comp]
  have hn := H.rightDerivedFunctorPlusUnit.naturality
    ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app
      ((HomotopyCategory.Plus.quotient A).obj L))
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [← reassoc_of% hn]
  erw [rightDerivedCompositionNatIso_fac_app_assoc F (G ⋙ H)]
  rw [(rightDerivedCompositionNatIso G H).hom.naturality,
    rightDerivedCompositionNatIso_fac_app_assoc G H]
  erw [mapHomotopyCategoryPlusCompIso_inv_app_quotient (Iso.refl (G ⋙ H)) (F.mapCochainComplexPlus.obj L)]
  simp only [mapHomotopyCategoryPlusCompIso_inv_app_quotient,
    mapHomotopyCategoryPlus_map_quotient, Functor.comp_map,
    ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
  refine qh_quotient_map_congr ?_ _
  ext n
  simp
  try erw [Category.comp_id, Category.id_comp]
  try erw [CategoryTheory.Functor.map_id]
  try rfl

end WeilConjectures.Etale.DerivedPushCocycle
end

end

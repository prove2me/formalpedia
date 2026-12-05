-- Prove2me | solution 1 for WeilConjectures.Etale.derivedBaseChange_homology_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:25.243281+00:00
-- url     : https://prove2.me/submissions/b5a3f146-5608-4140-a0cb-3b18adb8cc54

import Mathlib
import Definitions.hex_19.hex_fa.Def_WeilConjectures_PoincareDuality_TraceFKHigherDirectImageRightDerivedNat
import Theorems.hex_69.hex_2e.Thm_WeilConjectures_TraceFormula_Proj_higherDirectImageBaseChange_zero
import Theorems.hex_04.hex_60.Thm_WeilConjectures_TraceFormula_Proj_homologyMap_betaBC
import Theorems.hex_3a.hex_3b.Thm_WeilConjectures_TraceFormula_Proj_homologyMap_betaBC_zero
import Theorems.hex_78.hex_6e.Thm_WeilConjectures_Etale_derivedBaseChange_eq_exactLeftDerivedBaseChange
import Theorems.hex_de.hex_04.Thm_WeilConjectures_Etale_eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom
import Theorems.hex_bf.hex_5b.Thm_WeilConjectures_Etale_rightDerivedPlusReadNatIso_hom_app_pushforward
import Theorems.hex_44.hex_b9.Thm_WeilConjectures_Etale_smallEtaleBaseChangeMap_eq_bcMap
import Theorems.hex_23.hex_9e.Thm_WeilConjectures_Homological_exactLeftDerivedBaseChange_homology_single_resolution_comp

attribute [local instance] WeilConjectures.Etale.derivedBaseChangeComplex_preservesInjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.derivedBaseChange_homology_single`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Proj (betaBC eZero homologyMap_betaBC homologyMap_betaBC_zero higherDirectImageBaseChange_zero descG descG_comm)


open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso exactPlusHomologyNatIso rightDerivedPlusReadNatIso higherDirectImageRightDerivedNatIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}

/-- Cohomology of the derived base change map is the base change map for higher direct images -/
theorem _root_.solution (h : IsPullback g' f' f g)
    (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    (exactPlusHomologyNatIso (smallEtalePullback g) n).inv.app
          ((smallEtalePushforward f).rightDerivedFunctorPlus.obj
            ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) ≫
        (DerivedCategory.Plus.homologyFunctor _ n).map
          ((derivedBaseChange h.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj G) ≫
            (smallEtalePushforward f').rightDerivedFunctorPlus.map
              ((exactPlusSingleNatIso (smallEtalePullback g') 0).hom.app G)) ≫
          (rightDerivedPlusReadNatIso (smallEtalePushforward f') n).hom.app
              ((smallEtalePullback g').obj G) ≫
            (higherDirectImageRightDerivedNatIso f' n).inv.app ((smallEtalePullback g').obj G) =
      (smallEtalePullback g).map
          ((rightDerivedPlusReadNatIso (smallEtalePushforward f) n).hom.app G ≫
            (higherDirectImageRightDerivedNatIso f n).inv.app G) ≫
        higherDirectImageBaseChange h n G := by
  have hψ := descG_comm (smallEtalePullback g') (injectiveResolution G)
    (injectiveResolution ((smallEtalePullback g').obj G))
  rw [derivedBaseChange_eq_exactLeftDerivedBaseChange h.w,
    rightDerivedPlusReadNatIso_hom_app_pushforward f', rightDerivedPlusReadNatIso_hom_app_pushforward f]
  refine exactLeftDerivedBaseChange_homology_single_resolution_comp
    (smallEtalePullbackPushforwardAdjunction g') (smallEtalePullbackPushforwardAdjunction g)
    (smallEtalePushforwardExchange h.w) (injectiveResolution G)
    (injectiveResolution ((smallEtalePullback g').obj G))
    (descG (smallEtalePullback g') (injectiveResolution G)
      (injectiveResolution ((smallEtalePullback g').obj G))) hψ n
    ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward f) n).symm
    ((higherDirectImageRightDerivedNatIso f n).inv.app G)
    ((injectiveResolution ((smallEtalePullback g').obj G)).isoRightDerivedObj
      (smallEtalePushforward f') n).symm
    ((higherDirectImageRightDerivedNatIso f' n).inv.app ((smallEtalePullback g').obj G))
    (higherDirectImageBaseChange h n G)
    (betaBC h (injectiveResolution G) (injectiveResolution ((smallEtalePullback g').obj G))
      (descG (smallEtalePullback g') (injectiveResolution G)
        (injectiveResolution ((smallEtalePullback g').obj G)))) ?_ ?_
  · intro k
    rw [show (mateEquiv (smallEtalePullbackPushforwardAdjunction g')
        (smallEtalePullbackPushforwardAdjunction g)).symm (smallEtalePushforwardExchange h.w).hom =
        smallEtaleBaseChangeMap h.w from rfl, smallEtaleBaseChangeMap_eq_bcMap h]
    rfl
  cases n with
  | succ k =>
    have h1 := homologyMap_betaBC h (injectiveResolution G)
      (injectiveResolution ((smallEtalePullback g').obj G))
      (descG (smallEtalePullback g') (injectiveResolution G)
        (injectiveResolution ((smallEtalePullback g').obj G))) hψ k
    have e3 : (higherDirectImageRightDerivedNatIso f' (k + 1)).inv.app
          ((smallEtalePullback g').obj G) =
        ((injectiveResolution ((smallEtalePullback g').obj G)).isoRightDerivedObj
            (smallEtalePushforward f') (k + 1)).hom ≫
          (higherDirectImageIsoHomology f' (injectiveResolution ((smallEtalePullback g').obj G))
            k).inv := rfl
    have e4 : (higherDirectImageRightDerivedNatIso f (k + 1)).inv.app G =
        ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward f) (k + 1)).hom ≫
          (higherDirectImageIsoHomology f (injectiveResolution G) k).inv := rfl
    rw [e3, e4, Iso.symm_hom, Iso.symm_hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
      ← cancel_epi ((smallEtalePullback g).map
        (higherDirectImageIsoHomology f (injectiveResolution G) k).hom),
      reassoc_of% h1, Iso.hom_inv_id, Category.comp_id, Iso.map_hom_inv_id_assoc]
  | zero =>
    have h0 := homologyMap_betaBC_zero h (injectiveResolution G)
      (injectiveResolution ((smallEtalePullback g').obj G))
      (descG (smallEtalePullback g') (injectiveResolution G)
        (injectiveResolution ((smallEtalePullback g').obj G))) hψ
    have hz := higherDirectImageBaseChange_zero h (F := G)
    have k0 := eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom f
      (injectiveResolution G)
    have k0' := eZero_comp_isoRightDerivedObj_inv_comp_rightDerivedZeroIsoSelf_hom f'
      (injectiveResolution ((smallEtalePullback g').obj G))
    have k0r : eZero f (injectiveResolution G) ≫
        ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward f) 0).inv ≫
          (smallEtalePushforward f).rightDerivedZeroIsoSelf.hom.app G ≫
            (higherDirectImageZeroIso f).inv.app G = (higherDirectImageZeroIso f).inv.app G := by
      calc _ = (eZero f (injectiveResolution G) ≫
            ((injectiveResolution G).isoRightDerivedObj (smallEtalePushforward f) 0).inv ≫
              (smallEtalePushforward f).rightDerivedZeroIsoSelf.hom.app G) ≫
            (higherDirectImageZeroIso f).inv.app G := by simp only [Category.assoc]
        _ = _ := by rw [k0, Category.id_comp]
    have : IsIso (eZero f (injectiveResolution G)) := by
      dsimp only [eZero]
      infer_instance
    have e3 : (higherDirectImageRightDerivedNatIso f' 0).inv.app ((smallEtalePullback g').obj G) =
        (smallEtalePushforward f').rightDerivedZeroIsoSelf.hom.app
            ((smallEtalePullback g').obj G) ≫
          (higherDirectImageZeroIso f').inv.app ((smallEtalePullback g').obj G) := rfl
    have e4 : (higherDirectImageRightDerivedNatIso f 0).inv.app G =
        (smallEtalePushforward f).rightDerivedZeroIsoSelf.hom.app G ≫
          (higherDirectImageZeroIso f).inv.app G := rfl
    rw [e3, e4, Iso.symm_hom, Iso.symm_hom,
      ← cancel_epi ((smallEtalePullback g).map (eZero f (injectiveResolution G))),
      reassoc_of% h0, reassoc_of% k0', ← Functor.map_comp_assoc, k0r,
      ← cancel_mono ((higherDirectImageZeroIso f').hom.app ((smallEtalePullback g').obj G)),
      Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id, hz,
      ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]

end WeilConjectures.Etale
end

end

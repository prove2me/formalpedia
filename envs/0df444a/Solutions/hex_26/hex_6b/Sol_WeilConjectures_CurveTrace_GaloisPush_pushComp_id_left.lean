-- Prove2me | solution 1 for WeilConjectures.CurveTrace.GaloisPush.pushComp_id_left
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:24.409675+00:00
-- url     : https://prove2.me/submissions/b78a16dd-1c9a-48e9-948d-53b6f7b47aa6

import Mathlib
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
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
# Solution of `WeilConjectures.CurveTrace.GaloisPush.pushComp_id_left`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

section
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem pushComp_inv_app (H : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite Z)ᵒᵖ) :
    ((smallEtalePushforwardComp f g).inv.app H).hom.app V =
      H.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g).inv.app
        V.unop).op := rfl

theorem push_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (V : (SmallEtaleSite Y)ᵒᵖ) :
    ((smallEtalePushforward f).map φ).hom.app V = φ.hom.app (op ((smallEtaleBaseChange f).obj V.unop)) := rfl
end

variable {X X' X'' Y Y' Y'' : Scheme.{0}}
  {f : Y ⟶ X}

end WeilConjectures.Etale
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
open private smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


section Site
variable {X : Scheme.{0}}

theorem baseChangeId_hom_left (V : SmallEtaleSite X) :
    ((smallEtaleBaseChangeIdIso X).hom.app V).left = pullback.fst V.hom (𝟙 X) := by
  simp only [smallEtaleBaseChangeIdIso, Functor.fullyFaithfulCancelRight_hom_app]
  have h := congrArg (fun φ => φ.left) ((Scheme.Etale.forget X).map_preimage
    ((MorphismProperty.Over.pullbackCompForgetIso (𝟙 X)).hom.app V ≫
          Over.pullbackId.hom.app ((Scheme.Etale.forget X).obj V)))
  refine h.trans ?_
  simp [Over.pullbackId, conjugateIsoEquiv, conjugateEquiv_apply_app, Over.mapPullbackAdj, Over.mapId]
  exact Category.id_comp _

theorem baseChangeId_inv_left (V : SmallEtaleSite X) :
    ((smallEtaleBaseChangeIdIso X).inv.app V).left = pullback.lift (𝟙 _) V.hom (by simp) := by
  apply pullback.hom_ext
  · have h : ((smallEtaleBaseChangeIdIso X).inv.app V).left ≫ ((smallEtaleBaseChangeIdIso X).hom.app V).left =
        𝟙 _ := congrArg (fun φ => φ.left) ((smallEtaleBaseChangeIdIso X).inv_hom_id_app V)
    rw [baseChangeId_hom_left] at h
    rw [pullback.lift_fst]
    exact h
  · rw [pullback.lift_snd]
    exact MorphismProperty.Over.w ((smallEtaleBaseChangeIdIso X).inv.app V)

theorem pushId_hom_app (G : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite X)ᵒᵖ) :
    ((smallEtalePushforwardId X).hom.app G).hom.app V =
      G.obj.map ((smallEtaleBaseChangeIdIso X).inv.app V.unop).op := rfl

end Site

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


end WeilConjectures.CurveTrace.ConstantBaseChange

namespace WeilConjectures.CurveTrace.GaloisPush
open WeilConjectures.CurveTrace.ConstantBaseChange
set_option backward.isDefEq.respectTransparency.types false

section Unit
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

/-- The composition isomorphism of pushforwards with an identity on the left -/
theorem _root_.solution (H : SmallEtaleAbelianSheaf X) :
    (smallEtalePushforwardComp (𝟙 X) f).inv.app H ≫ (smallEtalePushforward f).map ((smallEtalePushforwardId X).hom.app H) =
      (eqToHom (congrArg smallEtalePushforward (Category.id_comp f))).app H := by
  ext ⟨V⟩ : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, pushComp_inv_app, push_map_app,
    ParallelComponents.Pasting.pushId_hom_app]
  erw [smallEtalePushforward_eqToHom_app_app (Category.id_comp f)]
  change H.obj.map _ ≫ H.obj.map _ = H.obj.map _
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp]
  erw [MorphismProperty.Comma.comp_left]
  erw [ParallelComponents.Pasting.baseChangeId_inv_left, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
  apply pullback.hom_ext
  · erw [Category.assoc, MorphismProperty.Over.pullbackComp_inv_app_left]
    simp [pullback.map]
    erw [pullbackLeftPullbackSndIso_hom_fst, pullback.lift_fst_assoc, pullback.lift_fst, Category.id_comp]
  · erw [Category.assoc, MorphismProperty.Over.pullbackComp_inv_app_left]
    simp [pullback.map]
    erw [pullbackLeftPullbackSndIso_hom_snd, pullback.lift_snd, pullback.lift_snd]
end Unit

variable {T Q U O : Scheme.{0}}

end WeilConjectures.CurveTrace.GaloisPush
end

end

-- Prove2me | solution 1 for WeilConjectures.Etale.ProperBaseChange.isIso_of_bijective_res_phiY
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:17:42.059538+00:00
-- url     : https://prove2.me/submissions/d83b4d81-7dac-40a8-a2a3-919b9af7a66d

import Mathlib
import Definitions.hex_c0.hex_d5.Def_WeilConjectures_Etale_BaseChangeEtale
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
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
# Solution of `WeilConjectures.Etale.ProperBaseChange.isIso_of_bijective_res_phiY`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.Etale.ProperBaseChange

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk ProLim CohPb

set_option backward.isDefEq.respectTransparency.types false

section Comp

variable {X₀ X₁ X₂ : Scheme.{0}}
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ X₂)

end Comp

section Paste

variable {X X₁ X₂ Y Y₁ Y₂ : Scheme.{0}}
  {f : Y ⟶ X}
  {f₁ : Y₁ ⟶ X₁}
  {f₂ : Y₂ ⟶ X₂}
  [QuasiCompact f]
  [QuasiSeparated f]
  [QuasiCompact f₁]
  [QuasiSeparated f₁]
  [QuasiCompact f₂]
  [QuasiSeparated f₂]
  {Ω : Type}
  [Field Ω]
  [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ X₂)

end Paste

section Converse

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f']

end Converse

/-- Base change for $R^nf_*$ can be checked on strict henselizations -/
theorem _root_.solution {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact f'] [QuasiSeparated f'] (n : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (H : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'),
      Function.Bijective (GabberAffine.res (phiY h s')
        ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n)) :
    IsIso (higherDirectImageBaseChange h n G) := by
  have hstalk : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X'),
      Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
        (higherDirectImageBaseChange h n G)) := by
    intro Ω _ _ s'
    have hPhi : Function.Bijective (PhiBC h s' n G) := by
      have := isIso_thetaBC h s' G
      have e : ⇑(PhiBC h s' n G) =
          (fun z ↦ z.comp (Ext.mk₀ (asIso (thetaBC h s' G)).hom) (add_zero n)) ∘
            ⇑(GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) ∘
              (fun w ↦ w.comp (Ext.mk₀ ((pstarIso (psh (s' ≫ g) f)).app G).hom) (add_zero n)) :=
        funext (TraceFormula.Finiteness.PhiBC_eq_res h s' n G)
      rw [e]
      exact (CohPb.ext_postcomp_bijective _ n).comp
        ((H Ω s').comp (CohPb.ext_postcomp_bijective _ n))
    have hχ : Function.Bijective ((sheafFiberPullbackIso g s').hom.app
        ((higherDirectImage f n).obj G)) := ConcreteCategory.bijective_of_isIso _
    have hc : (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
        (higherDirectImageBaseChange h n G)
          ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f n).obj G) z)) =
        (ShStalk.stalkEquiv s' f' n ((smallEtalePullback g').obj G)).symm ∘
          PhiBC h s' n G ∘ ShStalk.stalkEquiv (s' ≫ g) f n G := by
      funext z
      apply (ShStalk.stalkEquiv s' f' n ((smallEtalePullback g').obj G)).injective
      rw [stalk_baseChange h s' n G z]
      simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
    have hb : Function.Bijective (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
        (higherDirectImageBaseChange h n G)
          ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f n).obj G) z)) := by
      rw [hc]
      exact (ShStalk.stalkEquiv s' f' n _).symm.bijective.comp
        (hPhi.comp (ShStalk.stalkEquiv (s' ≫ g) f n G).bijective)
    exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h n G) y) hχ).1 hb
  have hP := isConservative_pointSmallEtale_ulift (fun t : X' ↦ algPt X' t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, algPt_default _ t⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun t : X' ↦
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt X' t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map (higherDirectImageBaseChange h n G)) := by
    rintro ⟨_, ⟨t⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (algPt X' t))).sheafFiber.map
      (higherDirectImageBaseChange h n G))
    rw [Etale.isIso_map_iff_of_iso (sheafFiberUliftIso _), ConcreteCategory.isIso_iff_bijective]
    exact hstalk _ (algPt X' t)
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso _

end WeilConjectures.Etale.ProperBaseChange
end

end

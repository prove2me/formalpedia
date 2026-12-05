-- Prove2me | solution 1 for WeilConjectures.Etale.ProperBaseChangeP1.bijective_unitTopX_pushforward_LC_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:53.469853+00:00
-- url     : https://prove2.me/submissions/d73a76b3-6e54-4d14-a520-a07bb77ed986

import Mathlib
import Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProperBaseChangeP1.bijective_unitTopX_pushforward_LC_of_isPullback`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.Etale.ProperBaseChangeP1.hasFiniteBiproducts_sheafX

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- Global sections of a finite pushforward of locally constant functions along a subscheme -/
theorem _root_.solution (M : Ab.{u + 1}) {Y Z' : Scheme.{u}}
    (π : Y ⟶ X) [IsFinite π] {g' : Z' ⟶ Y} {f' : Z' ⟶ Z} (h : IsPullback g' f' π i)
    (hg' : Function.Bijective (lcComap M g')) :
    Function.Bijective (unitTopX i ((smallEtalePushforward π).obj (LocConstU.LC M))) := by
  let G : SmallEtaleAbelianSheaf Y := LocConstU.LC M
  let tZ := (smallEtaleBaseChange i).obj (topEtale X)
  let Φ := fun x ↦ (lcRestrFlat g' M).hom.app
      (op ((smallEtaleBaseChange f').obj tZ))
      (((bcMap h).app G).hom.app (op tZ) x)
  have hΦ : Function.Bijective Φ :=
    (bijective_app_of_isIso _ _).comp (bijective_app_of_isIso _ _)
  let q := bcTauLeft h (topEtale X).hom ≫ pullback.fst _ _
  have hq : Φ ∘ unitTopX i ((smallEtalePushforward π).obj G) = lcComap M q := by
    funext σ
    let tX := topEtale X
    let η' := ((smallEtalePullbackPushforwardAdjunction g').unit.app G).hom.app
      (op ((smallEtaleBaseChange π).obj tX))
    have h1 := bcMap_transpose_apply h G tX σ
    change (lcRestrFlat _ M).hom.app _ (((bcMap h).app G).hom.app (op tZ) (unitTopX i _ σ)) = _
    erw [← h1]
    have hn := ConcreteCategory.congr_hom ((lcRestrFlat g' M).hom.naturality
      ((bcTau h).app tX).op) (η' σ)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
    erw [hn]
    have hr := congrArg (fun φ ↦ φ.hom.app (op ((smallEtaleBaseChange π).obj tX)) σ)
      (lcRestr_eq g' M)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at hr
    erw [← hr]
    rfl
  have hqb : Function.Bijective (lcComap M q) := by
    have : IsIso (topEtale X).hom := show IsIso (𝟙 X) from inferInstance
    have : IsIso (pullback.snd (topEtale X).hom i) := inferInstance
    have hq' : q = pullback.snd _ _ ≫ g' ≫ inv (pullback.snd (topEtale X).hom π) := by
      have e : q ≫ pullback.snd (topEtale X).hom π = pullback.snd _ _ ≫ g' := by
        simp only [q, Category.assoc]
        exact bcTauLeft_fst_snd h _
      calc q = (q ≫ pullback.snd (topEtale X).hom π) ≫ inv (pullback.snd (topEtale X).hom π) := by
            rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        _ = _ := by rw [e, Category.assoc]
    rw [hq']
    exact bijective_lcComap_comp M (bijective_lcComap_of_isIso M _)
      (bijective_lcComap_comp M hg' (bijective_lcComap_of_isIso M _))
  rw [← Function.Bijective.of_comp_iff' hΦ, hq]
  exact hqb

attribute [instance] FinDatum.isFinite

end WeilConjectures.Etale.ProperBaseChangeP1
end

end

-- Prove2me | Definitions.hex_b1.hex_64.Def_HodgeComputerFPT_PurityGlobal_ExtAux
-- name    : HodgeComputerFPT_PurityGlobal_ExtAux
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:46:24.463213+00:00
-- url     : https://prove2.me/theorems/b1648178-875a-5add-8366-5f6d1bc1a2ea
-- title:
--   PurityGlobal ExtAux: Generic Support-to-dR Naturality under Iso & Excision (`DepMB ~ 25 MB`)
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityGlobal_ExtAux` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI

/-!
# PurityGlobal ExtAux: Generic Support-to-dR Naturality under Iso & Excision (`DepMB ~ 25 MB`)
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham

namespace FptPurityGlobal

lemma H_dR_pullback_congr {K' : Type} [CommRing K'] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')} {sY : Y ⟶ Spec (CommRingCat.of K')} {f g : X ⟶ Y}
    (hfg : f = g) (hf : f ≫ sY = sX) (hg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hf hX hY n = H_dR_pullback hg hX hY n := by
  subst hfg; rfl

lemma H_dR_pullback_iso_injective {K' : Type} [CommRing K'] {X Y : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K')} {sY : Y ⟶ Spec (CommRingCat.of K')}
    (e : X ≅ Y) (he : e.hom ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    Function.Injective (H_dR_pullback he hX hY n) := by
  have hinv : e.inv ≫ sX = sY := by rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  refine Function.LeftInverse.injective (g := H_dR_pullback hinv hY hX n) fun x => ?_
  rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
  rw [H_dR_pullback_congr e.inv_hom_id _ (Category.id_comp sY) hY hY n, H_dR_pullback_id]
  rfl

lemma equiv_chain_symm_eq {K' A B C D E : Type} [CommRing K']
    [AddCommGroup A] [Module K' A] [AddCommGroup B] [Module K' B]
    [AddCommGroup C] [Module K' C] [AddCommGroup D] [Module K' D]
    [AddCommGroup E] [Module K' E]
    (e0 : A ≃ₗ[K'] B) (e1 : B ≃ₗ[K'] C) (e2 : C ≃ₗ[K'] D) (e3 : E ≃ₗ[K'] D) (x : E) :
    e3 x = e2 (e1 (e0 ((e0.trans (e1.trans (e2.trans e3.symm))).symm x))) := by
  have h := (e0.trans (e1.trans (e2.trans e3.symm))).apply_symm_apply x
  simp only [LinearEquiv.trans_apply] at h
  exact (congrArg e3 h).symm.trans (e3.apply_symm_apply _)

/-- Generic naturality of `H_dR_support_to_H_dR` under scheme isomorphism and excision. -/
structure PurityGlobalExtAuxBundle : Prop where
  H_dR_support_to_H_dR_iso :
    ∀ {K' : Type} [CommRing K'] {X₁ X₂ U₁ U₂ : Scheme.{0}}
      [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
      {sX₁ : X₁ ⟶ Spec (CommRingCat.of K')} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K')}
      {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
      {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
      (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
      (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
      (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
      (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
      (z : H_dR_support hj₂ hX₂ hU₂ n),
      H_dR_support_to_H_dR hj₁ hX₁ hU₁ n
          (H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z) =
        H_dR_pullback heX hX₁ hX₂ n (H_dR_support_to_H_dR hj₂ hX₂ hU₂ n z)
  H_dR_support_to_H_dR_iso_refl :
    ∀ {K' : Type} [CommRing K'] {X U₁ U₂ : Scheme.{0}}
      [X.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K')}
      {sU₁ : U₁ ⟶ Spec (CommRingCat.of K')} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K')}
      {j₁ : U₁ ⟶ X} {j₂ : U₂ ⟶ X} (hj₁ : j₁ ≫ sX = sU₁) (hj₂ : j₂ ≫ sX = sU₂)
      (eU : U₁ ≅ U₂) (heU : eU.hom ≫ sU₂ = sU₁) (hsq : eU.hom ≫ j₂ = j₁ ≫ (Iso.refl X).hom)
      (hX : Nonempty (FinAffineCover X)) (hU₁ : Nonempty (FinAffineCover U₁))
      (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
      (z : H_dR_support hj₂ hX hU₂ n),
      H_dR_support_to_H_dR hj₁ hX hU₁ n
          (H_dR_support_iso hj₁ hj₂ (Iso.refl X) eU (Category.id_comp _) heU hsq hX hX hU₁ hU₂ n z) =
        H_dR_support_to_H_dR hj₂ hX hU₂ n z
  H_dR_support_to_H_dR_restrict_iso_refl :
    ∀ {K' : Type} [CommRing K'] {X U W : Scheme.{0}}
      [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K')} {sU : U ⟶ Spec (CommRingCat.of K')}
      {sW : W ⟶ Spec (CommRingCat.of K')}
      {jU : U ⟶ X} {jW : W ⟶ U} {jXW : W ⟶ X}
      (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW) (hjXW : jXW ≫ sX = sW)
      (hsq : (Iso.refl W).hom ≫ jXW = (jW ≫ jU) ≫ (Iso.refl X).hom)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
      (hW : Nonempty (FinAffineCover W)) (n : ℤ)
      (hbij : Function.Bijective (H_dR_support_restrict hjU hjW hX hU hW n))
      (z : H_dR_support hjXW hX hW n),
      H_dR_support_to_H_dR hjW hU hW n
          (((H_dR_support_iso (by rw [Category.assoc, hjU, hjW]) hjXW
              (Iso.refl X) (Iso.refl W) (Category.id_comp _) (Category.id_comp _)
              hsq hX hX hW hW n).trans
            (LinearEquiv.ofBijective (H_dR_support_restrict hjU hjW hX hU hW n) hbij)) z) =
        H_dR_pullback hjU hU hX n (H_dR_support_to_H_dR hjXW hX hW n z)
  H_dR_support_to_H_dR_excision :
    ∀ {K' : Type} [CommRing K'] {X : Scheme.{0}} [X.IsSeparated]
      (sX : X ⟶ Spec (CommRingCat.of K')) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
      (hV : Nonempty (FinAffineCover V.toScheme)) (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme))
      (n : ℤ) (z : H_dR_support (j := U.ι) (sX := sX) rfl hX hU n),
      H_dR_support_to_H_dR (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov n
          (H_dR_support_excision sX hUV hX hU hV hUVcov n z) =
        H_dR_pullback (f := V.ι) (sY := sX) rfl hV hX n
          (H_dR_support_to_H_dR (j := U.ι) (sX := sX) rfl hX hU n z)

end FptPurityGlobal

end



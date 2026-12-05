-- Prove2me | solution 1 for WeilConjectures.Etale.isIso_higherShriekBaseChange_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:47.367278+00:00
-- url     : https://prove2.me/submissions/69508b37-20cb-454f-8480-d26319f4fea4

import Mathlib
import Definitions.hex_c3.hex_a4.Def_WeilConjectures_Etale_RSL_RelStepConclusionAt
import Theorems.hex_8a.hex_89.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_iso_comp_tc
import Theorems.hex_61.hex_03.Thm_WeilConjectures_Etale_psi_sig_self

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isIso_higherShriekBaseChange_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

namespace RSLk

open RSL

variable {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of B))

private instance isAffine_J₀ (i : I₀ s) : IsAffine ((J₀ s).obj i).1.left := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2

omit [IsSepClosed Ω] in
private theorem exists_e_aux {S T : Scheme.{0}} [IsAffine T] (g : T ⟶ S)
    [AlgebraicGeometry.Etale g] [IsSepClosed Ω] (s₁ : Spec (.of Ω) ⟶ S) (s' : Spec (.of Ω) ⟶ T)
    (hs : s' ≫ g = s₁) :
    ∃ e : Spec (OSh s₁) ⟶ Spec (OSh s'), IsIso e ∧
      e ≫ tc s' = @sig _ _ _ _ s₁ ⟨Scheme.Etale.mk g, Over.homMk s' hs⟩ ‹IsAffine T› := by
  subst hs
  exact ⟨inv (WeilConjectures.Etale.ShStalk.psi g s'), inferInstance,
    (IsIso.inv_comp_eq (WeilConjectures.Etale.ShStalk.psi g s')).mpr (psi_sig_self g s').symm⟩

private theorem spec_psi (i : I₀ s) :
    Spec.map (RSL.psi s i) = sig s ((J₀ s).obj i) ≫ ((J₀ s).obj i).1.left.isoSpec.hom := by
  show Spec.map _ = (Spec.map _ ≫ _) ≫ _
  exact ((Category.comp_id _).symm.trans (congrArg _ (Iso.inv_hom_id _).symm)).trans
    (Category.assoc _ _ _).symm

private theorem exists_e (i : I₀ s) :
    ∃ e : Spec (OSh s) ⟶ Spec (OSh (((J₀ s).obj i).2.left ≫ ((J₀ s).obj i).1.left.isoSpec.hom :
        Spec (.of Ω) ⟶ Spec (.of ((RSL.Rf s).obj (Opposite.op i))))),
      IsIso e ∧ e ≫ tc (((J₀ s).obj i).2.left ≫ ((J₀ s).obj i).1.left.isoSpec.hom :
        Spec (.of Ω) ⟶ Spec (.of ((RSL.Rf s).obj (Opposite.op i)))) = Spec.map (RSL.psi s i) := by
  have hE : AlgebraicGeometry.Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have hs : (((J₀ s).obj i).2.left ≫ ((J₀ s).obj i).1.left.isoSpec.hom) ≫
      (((J₀ s).obj i).1.left.isoSpec.inv ≫ ((J₀ s).obj i).1.hom) = s :=
    (Category.assoc _ _ _).trans ((congrArg (((J₀ s).obj i).2.left ≫ ·)
      (Iso.hom_inv_id_assoc _ _)).trans (Over.w ((J₀ s).obj i).2))
  obtain ⟨e, he, heq⟩ := exists_e_aux (((J₀ s).obj i).1.left.isoSpec.inv ≫ ((J₀ s).obj i).1.hom)
    s _ hs
  refine ⟨e, he, heq.trans ?_⟩
  refine (@sig_comp _ _ _ _ s _ ((J₀ s).obj i) (inferInstanceAs (IsAffine (Spec _))) _
    ⟨MorphismProperty.Over.homMk ((J₀ s).obj i).1.left.isoSpec.hom
      (Iso.hom_inv_id_assoc _ _) trivial, by apply Over.OverMorphism.ext; rfl⟩).symm.trans ?_
  exact (spec_psi s i).symm

private theorem isIso_hsbc_of_eq {U P Y U' P' Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y)
    (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P}
    {u : U' ⟶ U} {v v' : Y' ⟶ Y} (hvv : v' = v) (hJ : IsPullback u j' j i)
    (hP : IsPullback i p' p v) (q : ℕ)
    (H : ∀ hP' : IsPullback i p' p v', IsIso (higherShriekBaseChange j p j' p' hJ hP' q)) :
    IsIso (higherShriekBaseChange j p j' p' hJ hP q) := by
  subst hvv
  exact H hP

end RSLk

open RSLk in

/-- Base change from a stage to the strict henselization -/
theorem _root_.solution {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (i : I₀ s) (q : ℕ) {U' P' : Scheme.{0}} (j' : U' ⟶ P')
    (p' : P' ⟶ Spec (.of (OSh s))) [IsOpenImmersion j'] [QuasiCompact p'] [QuasiSeparated p']
    {i' : P' ⟶ bcP D (RSL.phi s i)} {u' : U' ⟶ bcW D e (RSL.phi s i)}
    (hJ : IsPullback u' j' (bcE D e (RSL.phi s i)) i')
    (hP : IsPullback i' p' (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i))))
      (Spec.map (CommRingCat.ofHom ((RSL.coc s).ι.app (Opposite.op i)).hom))) :
    IsIso (higherShriekBaseChange (bcE D e (RSL.phi s i))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i)))) j' p' hJ hP q) := by
  obtain ⟨E, hE, hEq⟩ := exists_e s i
  have hqc : QuasiCompact D.f := ElemFibData.quasiCompact_f D
  have hqs : QuasiSeparated D.f := ElemFibData.quasiSeparated_f D
  have : QuasiCompact (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i)))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact)
      (IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i)))) hqc
  have : QuasiSeparated (pullback.snd D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i)))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiSeparated)
      (IsPullback.of_hasPullback D.f (Spec.map (CommRingCat.ofHom (RSL.phi s i)))) hqs
  exact isIso_hsbc_of_eq _ _ _ _ hEq hJ hP q (fun hP' ↦
    isIso_higherShriekBaseChange_iso_comp_tc _ E _ _ _ _ hJ hP' q)

end WeilConjectures.Etale
end

end

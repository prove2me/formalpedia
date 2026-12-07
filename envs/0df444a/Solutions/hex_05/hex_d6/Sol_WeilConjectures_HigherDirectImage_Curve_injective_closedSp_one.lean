-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.injective_closedSp_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:49.708611+00:00
-- url     : https://prove2.me/submissions/a3945030-a507-41fb-bf32-2666248a8f06

import Mathlib
import Definitions.hex_80.hex_a0.Def_WeilConjectures_HigherDirectImage_CurveR1
import Definitions.hex_19.hex_41.Def_WeilConjectures_HigherDirectImage_CurveRadIntClosureHeavy
import Theorems.hex_94.hex_b8.Thm_WeilConjectures_HigherDirectImage_Curve_res_gbar_closedSp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.injective_closedSp_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Res WeilConjectures.HigherDirectImage.Closed WeilConjectures.Etale.GabberAffine WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.P1Proper.TorsorClass

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] (D : ElemFibData A)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ Spec (.of A)} {t : Spec (.of Ω') ⟶ Spec (.of A)}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)

variable [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

omit [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f] in
variable {D α} in

/-- `closedSp` is injective in degree one -/
theorem _root_.solution (hG : GeomSecHyp D α) (ℓ : ℕ) [NeZero ℓ] :
    Function.Injective (closedSp D α K 1 (const D.X (TorsionColim.zmodAb.{0} ℓ))
      (isTorsionSheaf_const_zmod D.X ℓ)) := by
  let M := TorsionColim.zmodAb.{0} ℓ
  have hT := torsorClass_cl M
  rw [injective_iff_map_eq_zero]
  intro y hy
  set x := (resI0Equiv D s K 1 (const D.X M) (isTorsionSheaf_const_zmod D.X ℓ)).symm y with hxdef
  have hyx : y = res (i0 D s) _ 1 x := by
    rw [hxdef]
    exact ((resI0Equiv D s K 1 _ _).apply_symm_apply y).symm
  rw [hyx] at hy ⊢
  obtain ⟨θ, hθ, he⟩ := res_gbar_closedSp D α K 1 _ (isTorsionSheaf_const_zmod D.X ℓ) x
  rw [hy, map_zero] at he
  have hgx : res (gT D α) _ 1 x = 0 := by
    have := congrArg (fun z ↦ z.comp (Ext.mk₀ (inv θ)) (add_zero 1)) he
    simpa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀] using this.symm
  let cI := (smallEtalePullbackConstantIso (pO D s)).app M
  let ξ : H1 (XO D s) M := x.comp (Ext.mk₀ cI.hom) (add_zero 1)

  have h1 : res1 (gT D α) M ξ = 0 := by
    change (res (gT D α) _ 1 ξ).comp _ (add_zero 1) = 0
    rw [Gabber.res_comp_mk₀, hgx, Ext.zero_comp, Ext.zero_comp]
  obtain ⟨P, hP⟩ := hT.surj (XO D s) ξ
  have hQ := hT.pullback _ _ (gT D α) P (P.pullback (gT D α)) _ (P.isPullback_pullback _)
    (P.act_pullback_fst _)
  rw [hP, h1] at hQ
  obtain ⟨sY, hsY⟩ := ((hT.eq_zero_iff _ _).1 hQ)
  obtain ⟨σ', hσ'⟩ := hG P.E P.p (sY ≫ pullback.fst P.p (gT D α)) (by
    rw [Category.assoc]
    erw [(P.isPullback_pullback (gT D α)).w]
    exact (reassoc_of% hsY) (gT D α))
  have hQ' := hT.pullback _ _ (gbar D s ≫ i0 D s) P (P.pullback (gbar D s ≫ i0 D s)) _
    (P.isPullback_pullback _) (P.act_pullback_fst _)
  have h0 : cl (X0bar D s) M (P.pullback (gbar D s ≫ i0 D s)) = 0 :=
    (hT.eq_zero_iff _ _).2 ⟨pullback.lift σ' (𝟙 _) (by rw [hσ', Category.id_comp]),
      pullback.lift_snd _ _ _⟩
  rw [h0, hP] at hQ'

  have h2 : res (gbar D s ≫ i0 D s) _ 1 ξ = 0 := by
    have := congrArg (fun z ↦ z.comp (Ext.mk₀ (constIso (gbar D s ≫ i0 D s) M).inv) (add_zero 1))
      hQ'.symm
    change ((res _ _ 1 ξ).comp _ (add_zero 1)).comp _ (add_zero 1) =
      (0 : Ext _ _ 1).comp _ (add_zero 1) at this
    rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id,
      Ext.zero_comp] at this
  have h3 : res (gbar D s) _ 1 (res (i0 D s) _ 1 ξ) = 0 := by
    rw [res_comp, h2, Ext.zero_comp]
  have h4 : res (i0 D s) _ 1 ξ = 0 :=
    (bijective_res_algebraicClosure (c0 D s) _ 1).1 (h3.trans (map_zero _).symm)
  rw [Gabber.res_comp_mk₀] at h4
  have := congrArg (fun z ↦ z.comp (Ext.mk₀ ((smallEtalePullback (i0 D s)).map cI.inv))
    (add_zero 1)) h4
  simpa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp] using this

end WeilConjectures.HigherDirectImage.Curve
end

end

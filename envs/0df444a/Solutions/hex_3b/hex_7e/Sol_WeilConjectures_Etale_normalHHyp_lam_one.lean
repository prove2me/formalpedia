-- Prove2me | solution 1 for WeilConjectures.Etale.normalHHyp_lam_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:58:29.234224+00:00
-- url     : https://prove2.me/submissions/4cccbb81-159f-4921-855e-2fcdde52418d

import Mathlib
import Definitions.hex_be.hex_f7.Def_WeilConjectures_Etale_SubsingletonOriginOfNormalDefs
import Definitions.hex_f3.hex_99.Def_WeilConjectures_Etale_SepLimit_IsLimitEtaleCone
import Theorems.hex_68.hex_f0.Thm_WeilConjectures_Etale_exists_stage_res1_eq_zero
import Theorems.hex_99.hex_49.Thm_WeilConjectures_Etale_subsingleton_H1_of_isLimit
import Theorems.hex_f4.hex_1b.Thm_WeilConjectures_Etale_subsingleton_H_of_ringRetract
import Theorems.hex_1f.hex_c0.Thm_WeilConjectures_Etale_subsingleton_H_tensor_of_isPurelyInseparable
import Theorems.hex_15.hex_c6.Thm_WeilConjectures_Etale_subsingleton_smallEtaleCohomology_of_H1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.normalHHyp_lam_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing FiniteFields.Etale
open scoped TensorProduct
open WeilConjectures.Etale WeilConjectures.PoincareDuality.AcycLocal WeilConjectures.P1Proper.Torsor0A5G WeilConjectures.Etale.SepLimit

namespace WeilConjectures.Etale

private theorem isAlgebraic_of_isAlgOver (A' K : Type) [CommRing A'] [IsDomain A'] [Field K]
    (φ : A' →+* K) (hinj : Function.Injective φ) (halg : IsAlgOver φ) :
    letI := φ.toAlgebra
    haveI : FaithfulSMul A' K := (faithfulSMul_iff_algebraMap_injective A' K).mpr hinj
    letI := FractionRing.liftAlgebra A' K
    Algebra.IsAlgebraic (FractionRing A') K := by
  letI := φ.toAlgebra
  haveI : FaithfulSMul A' K := (faithfulSMul_iff_algebraMap_injective A' K).mpr hinj
  letI := FractionRing.liftAlgebra A' K
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨c, hc, hint⟩ := halg x
  have hc' : algebraMap A' K c ∈ nonZeroDivisors K := mem_nonZeroDivisors_of_ne_zero hc
  have h1 : IsAlgebraic (FractionRing A') (algebraMap A' K c) := by
    rw [IsScalarTower.algebraMap_apply A' (FractionRing A') K]
    exact isAlgebraic_algebraMap _
  have h2 : IsIntegral A' (algebraMap A' K c * x) := hint
  exact IsAlgebraic.of_mul hc' h1 (h2.tower_top (A := FractionRing A')).isAlgebraic

/-- $H^1$ of the henselized affine line over a separably closed field vanishes -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ) :
    NormalHHyp (ℓ ^ (ν + 1)) (Lam.{0} ℓ ν) 1 := by
  intro A' _ _ _ _ _ _ K _ _ φ hinj halg hn _
  letI : Algebra A' (THens A' (maximalIdeal A')) := (tBase A' (maximalIdeal A')).toAlgebra
  letI := φ.toAlgebra
  set H' := THens A' (maximalIdeal A')
  set F := FractionRing A'
  haveI : FaithfulSMul A' K := (faithfulSMul_iff_algebraMap_injective A' K).mpr hinj
  letI : Algebra F K := FractionRing.liftAlgebra A' K
  haveI : Algebra.IsAlgebraic F K := isAlgebraic_of_isAlgOver A' K φ hinj halg
  set Ks := separableClosure F K
  haveI : IsSepClosed Ks := (separableClosure.isSepClosure F K).sep_closed
  set C := F ⊗[A'] H'

  let e : H' ⊗[A'] K ≃+* C ⊗[F] K :=
    (Algebra.TensorProduct.comm A' H' K).toRingEquiv.trans
      ((Algebra.TensorProduct.cancelBaseChange A' F K K H').symm.toRingEquiv.trans
        (Algebra.TensorProduct.comm F K C).toRingEquiv)
  suffices key : Subsingleton (SmallEtaleCohomology (Spec (.of (C ⊗[F] K)))
      (const (Spec (.of (C ⊗[F] K))) (Lam.{0} ℓ ν)) 1) from
    subsingleton_H_of_ringRetract (R := H' ⊗[A'] K) (S := C ⊗[F] K)
      (e : H' ⊗[A'] K →+* C ⊗[F] K) (e.symm : C ⊗[F] K →+* H' ⊗[A'] K)
      (fun x ↦ e.symm_apply_apply x) _ 1 key

  refine subsingleton_H_tensor_of_isPurelyInseparable F C Ks K _ 1 ?_

  refine subsingleton_smallEtaleCohomology_of_H1 _ _ ?_

  have hM : IsUnit ((Nat.card (Lam.{0} ℓ ν) : ℕ) : A') := by
    have : Nat.card (Lam.{0} ℓ ν) = ℓ ^ (ν + 1) := by
      change Nat.card (ULift (ZMod (ℓ ^ (ν + 1)))) = _
      rw [Nat.card_ulift, Nat.card_zmod]
    rw [this]
    exact hn
  haveI : Finite (Lam.{0} ℓ ν) := by
    change Finite (ULift (ZMod (ℓ ^ (ν + 1))))
    haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    infer_instance
  haveI : ∀ {i j : (FinSub F Ks)ᵒᵖ} (a : i ⟶ j), IsAffineHom ((etaleSystem F Ks C).map a).left :=
    fun a ↦ (inferInstance : IsAffineHom (Spec.map _))
  haveI : ∀ i, CompactSpace ((etaleSystem F Ks C).obj i).left :=
    fun i ↦ (inferInstance : CompactSpace (Spec _))
  haveI : ∀ i, QuasiSeparatedSpace ((etaleSystem F Ks C).obj i).left :=
    fun i ↦ (inferInstance : QuasiSeparatedSpace (Spec _))
  exact subsingleton_H1_of_isLimit (isLimitEtaleCone F Ks C)
    (Spec.map (CommRingCat.ofHom (algebraMap C (C ⊗[F] Ks))))
    (fun i ↦ by
      change Spec.map _ ≫ Spec.map _ = _
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro c
      rfl)
    (Lam.{0} ℓ ν) (exists_stage_res1_eq_zero A' F Ks C (Lam.{0} ℓ ν) hM AlgEquiv.refl)

end WeilConjectures.Etale
end

end

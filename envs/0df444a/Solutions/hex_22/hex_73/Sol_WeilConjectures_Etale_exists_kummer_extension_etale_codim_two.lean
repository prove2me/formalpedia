-- Prove2me | solution 1 for WeilConjectures.Etale.exists_kummer_extension_etale_codim_two
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:38:52.163759+00:00
-- url     : https://prove2.me/submissions/6c6bb405-865d-4377-a10b-a41b910a7e53

import Mathlib
import Theorems.hex_ef.hex_81.Thm_Polynomial_henselianOrigin_isDomain_and_isIntegrallyClosed
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
import Theorems.hex_f0.hex_3f.Thm_WeilConjectures_Etale_exists_kummer_field
import Theorems.hex_28.hex_f9.Thm_WeilConjectures_Etale_exists_open_etale_of_isIntegralClosure
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_41.hex_07.Thm_WeilConjectures_Etale_exists_uniformizers_of_ne_zero
import Theorems.hex_69.hex_bb.Thm_WeilConjectures_Etale_integralClosure_finite_and_exists_isEtaleAt
import Theorems.hex_cf.hex_f9.Thm_WeilConjectures_Etale_normalization_and_tHens_tensor_normal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_kummer_extension_etale_codim_two`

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

open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- After a Kummer extension, the normalization is étale off codimension two -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (E : Type) [CommRing E] [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Algebra.Etale BF E]
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) BF E]
    (K L : Type) [Field K] [Field L] [Algebra BF K] [IsFractionRing BF K] [Algebra E L]
    [IsFractionRing E L] [Algebra K L] [Algebra BF L] [IsScalarTower BF K L] [IsScalarTower BF E L]
    [IsGalois K L] [FiniteDimensional K L] (hm : IsUnit ((Module.finrank K L : ℕ) : A)) :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∃ (F₂ : Type) (_ : Field F₂) (_ : Algebra F F₂) (_ : Algebra A F₂)
      (_ : IsScalarTower A F F₂), FiniteDimensional F F₂ ∧ Algebra.IsSeparable F F₂ ∧
    ∃ (A₂ : Type) (_ : CommRing A₂) (_ : Algebra A A₂) (_ : Algebra A₂ F₂)
      (_ : IsScalarTower A A₂ F₂) (_ : IsIntegralClosure A₂ A F₂),
      Module.Finite A A₂ ∧ IsNoetherianRing A₂ ∧ IsIntegrallyClosed A₂ ∧ IsDomain A₂ ∧
      (∃ h : HenselianLocalRing A₂, letI := h; IsSepClosed (ResidueField A₂)) ∧
      IsDomain (THens A (maximalIdeal A) ⊗[A] A₂) ∧
      IsNoetherianRing (THens A (maximalIdeal A) ⊗[A] A₂) ∧
      IsIntegrallyClosed (THens A (maximalIdeal A) ⊗[A] A₂) ∧
      Module.Finite (THens A (maximalIdeal A) ⊗[A] A₂)
        (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
          ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E)) ∧
      ∃ V : TopologicalSpace.Opens (PrimeSpectrum A₂), PrimeSpectrum.ComplementCodimAtLeastTwo V ∧
        ∀ (Q : Ideal (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
            ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))) [Q.IsPrime],
          (⟨Q.comap ((algebraMap (THens A (maximalIdeal A) ⊗[A] A₂)
              (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
                ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))).comp
              (Algebra.TensorProduct.includeRight (R := A) (A := THens A (maximalIdeal A))
                (B := A₂)).toRingHom), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V →
          Algebra.IsEtaleAt (THens A (maximalIdeal A) ⊗[A] A₂) Q := by
  classical
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  set H := THens A (maximalIdeal A)

  haveI : IsDomain H := isDomain_tHens A (maximalIdeal A)
  haveI : Module.Flat A H := tBase_flat A (maximalIdeal A)
  haveI : FaithfulSMul A H := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  haveI : IsNoetherianRing H :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization _
  obtain ⟨eo⟩ := exists_pairHenselization_origin_algEquiv A
  obtain ⟨_, hico⟩ := Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed A
  haveI : IsIntegrallyClosed H := hico.of_equiv eo.toRingEquiv.symm
  haveI : IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF := ‹_›
  have hA0H : Algebra.algebraMapSubmonoid H A⁰ ≤ H⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero ha
      (FaithfulSMul.algebraMap_injective A H (h.trans (map_zero _).symm))
  haveI : IsDomain BF := IsLocalization.isDomain_of_le_nonZeroDivisors (S := BF) hA0H

  obtain ⟨hfin₁, f, hf0, hfE⟩ := integralClosure_finite_and_exists_isEtaleAt A H BF E
  haveI := hfin₁
  obtain ⟨s, -, hs2, hs3⟩ := exists_uniformizers_of_ne_zero A f hf0
  choose π hπ using hs3
  let a : s → A := fun k ↦ π k.1 k.2

  have hm0 : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨F₂, _, _, _, _, hfd, hsep, w, hw, hgen⟩ :=
    exists_kummer_field A F a (fun k ↦ (hπ k.1 k.2).2.1) (Module.finrank K L) hm0 hm
  obtain ⟨hfinA₂, hnoethA₂, hnormA₂, hhens, hsepres, hdomB₂, hnoethB₂, hnormB₂⟩ :=
    normalization_and_tHens_tensor_normal A F F₂
  refine ⟨F₂, inferInstance, inferInstance, inferInstance, inferInstance, hfd, hsep,
    integralClosure A F₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hfinA₂, hnoethA₂, hnormA₂, inferInstance, ⟨hhens, hsepres⟩, hdomB₂, hnoethB₂,
    hnormB₂, ?_⟩
  exact exists_open_etale_of_isIntegralClosure A F BF E K L hm F₂ a w hw hgen
    (integralClosure A F₂) f hf0 hfE (fun p _ hp1 hfp ↦ by
      have hps := hs2 p ‹_› hp1 hfp
      obtain ⟨hπp, hπ0, hπloc, -⟩ := hπ p hps
      refine ⟨π p hps, ⟨p, hps⟩, hπp, hπ0, hπloc, rfl, ?_⟩
      rintro ⟨q, hq⟩ hne
      exact (hπ q hq).2.2.2 p hps fun h ↦ hne (Subtype.ext h.symm))
    hdomB₂ hnoethB₂ hnormB₂

end WeilConjectures.Etale
end

end

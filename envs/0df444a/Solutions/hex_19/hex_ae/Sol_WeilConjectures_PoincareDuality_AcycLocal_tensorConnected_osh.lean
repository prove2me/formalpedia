-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_osh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:21.296913+00:00
-- url     : https://prove2.me/submissions/ad57ff57-67ef-4818-b778-4c3b6a1ec69c

import Mathlib
import Theorems.hex_dd.hex_f9.Thm_WeilConjectures_PoincareDuality_AcycLocal_kc_data
import Theorems.hex_1c.hex_35.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorConnected_origin
import Theorems.hex_c5.hex_22.Thm_WeilConjectures_PoincareDuality_AcycLocal_tensorRight_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_osh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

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

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

section Base

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

end Base

section TensorRight

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

end TensorRight

section Main

variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

variable [hPm : (Px a).IsMaximal] (hPc : (Px a).comap C = maximalIdeal A)

include hPc in

/-- Connectedness of the generic fibre over a strict henselization -/
theorem _root_.solution {K : Type} [Field K] (φ : A →+* K) (hφ : IsAlgOver φ) :
    TensorConnected (baseOSh a) φ := by
  obtain ⟨g, hg, hH, hN, hR, K₁, hK₁, hKK, hKf, φ₁, hφ₁, hφ₁alg, χ, lam, hlam⟩ :=
    kc_data a hPc φ hφ
  have hKe := tensorConnected_origin (A1 g) φ₁ hφ₁alg
  letI : Algebra A (OSh a) := (baseOSh a).toAlgebra
  have hj₁ := tensorRight_injective (OSh a) φ K₁
  intro e he
  rcases hKe (χ e) (he.map χ) with h | h
  · left
    apply hj₁
    rw [← hlam, h, map_zero, map_zero]
  · right
    apply hj₁
    rw [← hlam, h, map_one, map_one]

end Main

end WeilConjectures.PoincareDuality.AcycLocal
end

end

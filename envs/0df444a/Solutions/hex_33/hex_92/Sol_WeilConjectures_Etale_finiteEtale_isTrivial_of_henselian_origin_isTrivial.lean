-- Prove2me | solution 1 for WeilConjectures.Etale.finiteEtale_isTrivial_of_henselian_origin_isTrivial
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:29.636346+00:00
-- url     : https://prove2.me/submissions/b867b36d-468d-4e5d-bc94-2a8b6fb07a75

import Mathlib
import Theorems.hex_f8.hex_9e.Thm_Algebra_finite_etale_equiv_pi_of_isSepClosed_residue
import Theorems.hex_26.hex_0b.Thm_Polynomial_henselianOrigin_strict
import Theorems.hex_9d.hex_6b.Thm_WeilConjectures_Etale_FormalCoverTrivializations_henselianOrigin_formal_cover_compatible_trivializations
import Theorems.hex_4c.hex_24.Thm_WeilConjectures_Etale_bijective_completedOpen_appTop
import Theorems.hex_5a.hex_49.Thm_WeilConjectures_Etale_bijective_levelSections
import Theorems.hex_e1.hex_62.Thm_WeilConjectures_Etale_exists_formalSections
import Theorems.hex_67.hex_71.Thm_WeilConjectures_Etale_faithfullyFlat_formalCompletionMap
import Theorems.hex_be.hex_e6.Thm_WeilConjectures_Etale_finite_etale_of_tensor_algEquiv_pi
import Theorems.hex_b3.hex_d5.Thm_WeilConjectures_Etale_henselianOrigin_finiteEtale_sections_extension
import Theorems.hex_d0.hex_60.Thm_WeilConjectures_Etale_henselianOrigin_sections_formal_completion
import Theorems.hex_82.hex_70.Thm_WeilConjectures_Etale_nonempty_algEquiv_pi_of_formalSections
import Theorems.hex_a1.hex_b0.Thm_WeilConjectures_Etale_nonempty_level_zero
import Theorems.hex_6c.hex_75.Thm_WeilConjectures_Etale_nonempty_trivialization_completed_of_original
import Theorems.hex_20.hex_e3.Thm_WeilConjectures_Etale_ringEquiv_eq_of_trunc_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteEtale_isTrivial_of_henselian_origin_isTrivial`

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

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale.FormalCoverTrivializations WeilConjectures.Etale.PuncturedSectionAlgebra

namespace WeilConjectures.Etale

/-- Lemma 2.3.4: a finite étale cover of $V'$ trivial at level zero is trivial -/
theorem _root_.solution
    (A : Type) [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsNoetherianRing A] [IsDomain A] [IsIntegrallyClosed A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    {Vprime : Scheme.{0}} (π : Vprime ⟶ (originalOpen A V).toScheme) [IsFinite π] [Etale π]
    (r : ℕ)
    (h0 : Nonempty ((smallEtaleBaseChange (pullback.fst (originalOpen A V).ι
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Polynomial.henselianPowerIdeal A (0 + 1))))))).obj
        (MorphismProperty.Over.mk ⊤ π inferInstance) ≅ splitObject (originalLevel A V 0) r)) :
    letI : Algebra (Polynomial.henselianOrigin A) Γ(Vprime, ⊤) :=
      (sectionRingMap (π ≫ (originalOpen A V).ι)).toAlgebra
    (∃ N : ℕ, Nonempty (Γ(Vprime, ⊤) ≃ₐ[Polynomial.henselianOrigin A]
      (Fin N → Polynomial.henselianOrigin A))) ∧
      IsPullback Vprime.toSpecΓ π (sectionCoverMap (π ≫ (originalOpen A V).ι))
        (originalOpen A V).ι := by
  letI algB : Algebra (Polynomial.henselianOrigin A) Γ(Vprime, ⊤) :=
    (sectionRingMap (π ≫ (originalOpen A V).ι)).toAlgebra
  obtain ⟨eC, hT, -, -, ⟨tc⟩, hLift⟩ :=
    henselianOrigin_formal_cover_compatible_trivializations A V hV
  obtain ⟨e9, hT9, -, -, hsec⟩ := henselianOrigin_sections_formal_completion A V hV
  have h9 : e9 = eC := ringEquiv_eq_of_trunc_eq e9 eC fun n z ↦ (hT9 n z).symm.trans (hT n z)
  subst h9
  letI algS : Algebra (Polynomial.henselianOrigin A) (PowerSeries A) :=
    (formalCompletionMap A e9).toAlgebra
  let Uh := completedOpen A V e9
  let E := completedObject (S := PowerSeries A) π
  haveI : IsFinite E.hom := completedCoverFinite (S := PowerSeries A) π
  obtain ⟨e0⟩ := nonempty_trivialization_completed_of_original A V e9 tc π r h0
  obtain ⟨-, hL⟩ := hLift π
  obtain ⟨-, ⟨e, ⟨-, -, he⟩, -⟩⟩ := hL r e0
  have hθ := bijective_levelSections A V hV e9 tc
  obtain ⟨eB, heB, -, hcart9⟩ := hsec π
  have hinc : E.hom ≫ Uh.ι = pullback.snd (π ≫ (originalOpen A V).ι)
      (formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A)) :=
    completedCoverToOpen_inclusion (S := PowerSeries A) π
  have hcart : IsPullback E.left.toSpecΓ E.hom (sectionCoverMap (E.hom ≫ Uh.ι)) Uh.ι := by
    rw [hinc]
    exact hcart9
  obtain ⟨σ, hσ, hσ0⟩ := exists_formalSections Uh E r e he hθ hcart
  have hU := bijective_completedOpen_appTop A V hV e9 hT
  have hne := nonempty_level_zero A V hV e9 tc
  obtain ⟨e15⟩ := nonempty_algEquiv_pi_of_formalSections Uh hU E r hne (e 0) σ hσ hσ0
  letI : Algebra (PowerSeries A) (Γ(Vprime, ⊤) ⊗[Polynomial.henselianOrigin A] PowerSeries A) :=
    Algebra.TensorProduct.rightAlgebra
  have h3 : sectionRingMap (E.hom ≫ Uh.ι) = sectionRingMap (pullback.snd
      (π ≫ (originalOpen A V).ι)
      (formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A))) :=
    congrArg sectionRingMap hinc
  obtain ⟨fB, hfB⟩ : ∃ f : (Γ(Vprime, ⊤) ⊗[Polynomial.henselianOrigin A] PowerSeries A) ≃+*
      Γ(completedCover (S := PowerSeries A) π, ⊤), ∀ s, f (algebraMap (PowerSeries A)
        (Γ(Vprime, ⊤) ⊗[Polynomial.henselianOrigin A] PowerSeries A) s) =
          sectionRingMap (pullback.snd (π ≫ (originalOpen A V).ι)
            (formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A))) s := by
    letI : Algebra (PowerSeries A) Γ(completedCover (S := PowerSeries A) π, ⊤) :=
      (sectionRingMap (pullback.snd (π ≫ (originalOpen A V).ι)
        (formalBaseMorphism (R := Polynomial.henselianOrigin A) (S := PowerSeries A)))).toAlgebra
    exact ⟨eB.toRingEquiv, eB.commutes⟩
  obtain ⟨f15, hf15⟩ : ∃ f : Γ(E.left, ⊤) ≃+* (Fin r → PowerSeries A),
      ∀ s, f (sectionRingMap (E.hom ≫ Uh.ι) s) =
        algebraMap (PowerSeries A) (Fin r → PowerSeries A) s := by
    letI : Algebra (PowerSeries A) Γ(E.left, ⊤) := (sectionRingMap (E.hom ≫ Uh.ι)).toAlgebra
    exact ⟨e15.toRingEquiv, e15.commutes⟩
  let c : (Γ(Vprime, ⊤) ⊗[Polynomial.henselianOrigin A] PowerSeries A) ≃ₐ[PowerSeries A]
      (Fin r → PowerSeries A) :=
    AlgEquiv.ofRingEquiv (f := fB.trans f15) fun s ↦ by
      change f15 (fB (algebraMap _ _ s)) = _
      rw [hfB, ← h3]
      exact hf15 s
  haveI : Module.FaithfullyFlat (Polynomial.henselianOrigin A) (PowerSeries A) :=
    faithfullyFlat_formalCompletionMap A e9 hT
  obtain ⟨hfin, het⟩ := finite_etale_of_tensor_algEquiv_pi (Polynomial.henselianOrigin A)
    Γ(Vprime, ⊤) (PowerSeries A) r ⟨c⟩
  obtain ⟨hhens, hsep⟩ := Polynomial.henselianOrigin_strict A
  obtain ⟨N, hN⟩ := Algebra.finite_etale_equiv_pi_of_isSepClosed_residue
    (Polynomial.henselianOrigin A) Γ(Vprime, ⊤)
  exact ⟨⟨N, hN⟩, (henselianOrigin_finiteEtale_sections_extension A V hV π).1⟩

end WeilConjectures.Etale
end

end

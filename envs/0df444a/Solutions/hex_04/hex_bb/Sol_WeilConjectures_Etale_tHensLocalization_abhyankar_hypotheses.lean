-- Prove2me | solution 1 for WeilConjectures.Etale.tHensLocalization_abhyankar_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:18:54.535152+00:00
-- url     : https://prove2.me/submissions/21b61962-5868-46c1-97e1-3d9b595a4a74

import Mathlib
import Definitions.hex_02.hex_d0.Def_WeilConjectures_PoincareDuality_AcycLocalNormalCaseHeavy
import Theorems.hex_ef.hex_81.Thm_Polynomial_henselianOrigin_isDomain_and_isIntegrallyClosed
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_f6.hex_f8.Thm_WeilConjectures_Etale_adjoinRoot_X_pow_sub_C_isDomain_and_regular
import Theorems.hex_60.hex_4f.Thm_WeilConjectures_Etale_adjoinRoot_X_pow_sub_C_isIntegrallyClosed
import Theorems.hex_ab.hex_13.Thm_WeilConjectures_Etale_exists_pairHenselization_origin_algEquiv
import Theorems.hex_ba.hex_fd.Thm_WeilConjectures_Etale_isDiscreteValuationRing_localization_span_singleton
import Theorems.hex_6c.hex_ca.Thm_WeilConjectures_Etale_tHensLocalization_primes_over_uniformizer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.tHensLocalization_abhyankar_hypotheses`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.largeIndex_essentiallySmall WeilConjectures.Etale.smallToLarge WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp largeIndex_essentiallySmall smallToLarge targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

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

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale WeilConjectures.PoincareDuality.Normalization

section THensTools

variable (A : Type) [CommRing A] (I : Ideal A)

lemma tEval_tBase [HenselianRing A I] (a : A) : tEval A I (tBase A I a) = a := by
  letI : Algebra A[X] A := (Polynomial.evalRingHom 0).toAlgebra
  change liftOut (tIdeal A I) I (tIdeal_map_le A I) (algebraMap A[X] (THens A I) (C a)) = a
  rw [liftOut_algebraMap]
  exact eval_C

end THensTools

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- The hypotheses of Abhyankar's lemma for $A\{t\}$ localized at a height one prime -/
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [HenselianLocalRing A] (p : Ideal A) [p.IsPrime]
    (π : A) (hπ0 : π ≠ 0) (hπp : π ∈ p)
    (hπ : ∀ a ∈ p, ∃ s, s ∉ p ∧ s * a ∈ Ideal.span {π}) (n : ℕ) (hn : IsUnit (n : A))
    (R : Type) [CommRing R] [Algebra (THens A (maximalIdeal A)) R]
    [hloc : IsLocalization (p.primeCompl.map (tBase A (maximalIdeal A))) R]
    (ϖ : R) (hϖ : ϖ = algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π))
    (f : R[X]) (hf : f = X ^ n - C ϖ) :
    ∃ _ : IsDomain R, IsNoetherianRing R ∧ IsUnit (n : R) ∧ IsDomain (AdjoinRoot f) ∧
      IsIntegrallyClosed (AdjoinRoot f) ∧
      (∀ (m : Ideal (AdjoinRoot f)) [m.IsMaximal], AdjoinRoot.root f ∈ m →
        IsRegularLocalRing (Localization.AtPrime m) ∧
          ringKrullDim (Localization.AtPrime m) = 2) ∧
      ∀ (𝔭 : Ideal R) [𝔭.IsPrime], ϖ ∈ 𝔭 → ¬ 𝔭.IsMaximal →
        IsDiscreteValuationRing (Localization.AtPrime 𝔭) ∧
          Irreducible (algebraMap R (Localization.AtPrime 𝔭) ϖ) := by
  subst hϖ
  haveI hBdom : IsDomain (THens A (maximalIdeal A)) := isDomain_tHens A (maximalIdeal A)
  haveI hBnoeth : IsNoetherianRing (THens A (maximalIdeal A)) :=
    WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization
      (tIdeal A (maximalIdeal A))
  haveI hBnormal : IsIntegrallyClosed (THens A (maximalIdeal A)) := by
    obtain ⟨e⟩ := exists_pairHenselization_origin_algEquiv A
    haveI := (Polynomial.henselianOrigin_isDomain_and_isIntegrallyClosed A).2
    exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv
  have htB0 : ∀ s : A, s ≠ 0 → tBase A (maximalIdeal A) s ≠ 0 := by
    intro s hs h
    apply hs
    have := congrArg (tEval A (maximalIdeal A)) h
    rwa [tEval_tBase, map_zero] at this
  have hM : p.primeCompl.map (tBase A (maximalIdeal A)) ≤
      nonZeroDivisors (THens A (maximalIdeal A)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (htB0 s fun h ↦ hs (h ▸ p.zero_mem))
  haveI hRdom : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hM
  haveI hRnoeth : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing (p.primeCompl.map (tBase A (maximalIdeal A))) R hBnoeth
  haveI hRnormal : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R (p.primeCompl.map (tBase A (maximalIdeal A))) hM
  have hnR : IsUnit ((n : ℕ) : R) := by
    have := (hn.map (tBase A (maximalIdeal A))).map
      (algebraMap (THens A (maximalIdeal A)) R)
    rwa [map_natCast, map_natCast] at this
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at hn
    · exact h
  have hϖ0 : algebraMap (THens A (maximalIdeal A)) R (tBase A (maximalIdeal A) π) ≠ 0 := by
    intro h
    exact htB0 π hπ0 ((IsLocalization.injective R hM) (h.trans (map_zero _).symm))
  obtain ⟨hprime, hnmax, hgen⟩ := tHensLocalization_primes_over_uniformizer A p π hπp hπ R
  obtain ⟨hdom, hreg⟩ := adjoinRoot_X_pow_sub_C_isDomain_and_regular _ n hnpos hprime hϖ0 hnmax
    hgen f hf
  haveI := hdom
  have hic := adjoinRoot_X_pow_sub_C_isIntegrallyClosed _ n hnR hϖ0 f hf hreg
  refine ⟨hRdom, hRnoeth, hnR, hdom, hic, hreg, ?_⟩
  intro 𝔭 h𝔭 hmem hnm
  by_cases h : 𝔭 = Ideal.span {algebraMap (THens A (maximalIdeal A)) R
      (tBase A (maximalIdeal A) π)}
  · subst h
    exact isDiscreteValuationRing_localization_span_singleton _ hϖ0
  · exact absurd (hgen 𝔭 h𝔭 hmem h).1 hnm

end WeilConjectures.Etale
end

end

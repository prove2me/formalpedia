-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.etale_of_injective_of_isSeparable
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:52:01.662194+00:00
-- url     : https://prove2.me/submissions/9ac5c2b4-7226-4bc6-a51b-a6799ca1ec05

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.etale_of_injective_of_isSeparable`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open IntermediateField

namespace WeilConjectures.TraceFormula.Finiteness

attribute [local instance] Ideal.Quotient.field in

/-- A subalgebra of a finite reduced algebra over a field whose elements are separable at each maximal ideal is étale -/
theorem _root_.solution {K A E : Type*} [Field K] [CommRing A] [CommRing E]
    [Algebra K A] [Algebra K E] [Module.Finite K E] [IsReduced E] (ι : A →ₐ[K] E)
    (hι : Function.Injective ι)
    (hsep : ∀ (a : A) (M : Ideal E) [M.IsMaximal], IsSeparable K (Ideal.Quotient.mk M (ι a))) :
    Algebra.Etale K A := by
  have : Module.Finite K A := Module.Finite.of_injective ι.toLinearMap hι
  have : IsReduced A := isReduced_of_injective ι hι
  have : IsArtinianRing A := .of_finite K A
  let := ι.toRingHom.toAlgebra
  have : Algebra.IsIntegral A E := by
    refine ⟨fun x ↦ ?_⟩
    have hK : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    have : IsScalarTower K A E := .of_algebraMap_eq fun r ↦ (ι.commutes r).symm
    exact hK.tower_top
  have hfac (I : MaximalSpectrum A) : Algebra.FormallyEtale K (A ⧸ I.asIdeal) := by
    obtain ⟨M, hM, hMI⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral I.asIdeal
      (by rw [show RingHom.ker (algebraMap A E) = ⊥ from (RingHom.injective_iff_ker_eq_bot _).1 hι];
          exact bot_le)
    let φ : A ⧸ I.asIdeal →ₐ[K] E ⧸ M :=
      Ideal.quotientMapₐ M ι (le_of_eq hMI.symm)
    have hφ : Function.Injective φ := Ideal.quotientMap_injective' (H := le_of_eq hMI.symm) (le_of_eq hMI)
    rw [Algebra.FormallyEtale.iff_isSeparable]
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h := hsep a M
    unfold IsSeparable at h ⊢
    rwa [← minpoly.algHom_eq φ hφ]
  have : Algebra.FormallyEtale K (Π I : MaximalSpectrum A, A ⧸ I.asIdeal) :=
    Algebra.FormallyEtale.pi_iff _ |>.2 hfac
  have : Algebra.FormallyEtale K A :=
    .of_equiv ((IsArtinianRing.equivPi A).restrictScalars K).symm
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end WeilConjectures.TraceFormula.Finiteness
end

end

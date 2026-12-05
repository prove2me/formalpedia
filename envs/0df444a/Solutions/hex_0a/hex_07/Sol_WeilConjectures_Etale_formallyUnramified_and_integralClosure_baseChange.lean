-- Prove2me | solution 1 for WeilConjectures.Etale.formallyUnramified_and_integralClosure_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T04:57:17.221121+00:00
-- url     : https://prove2.me/submissions/5278e5bb-c2e9-4867-8436-9cf2d07ecd22

import Mathlib
import Theorems.hex_ac.hex_b1.Thm_WeilConjectures_Etale_exists_eq_of_isIntegral_away
import Theorems.hex_ff.hex_bb.Thm_WeilConjectures_Etale_formallyUnramified_adjoinRoot_pow_tensor
import Theorems.hex_81.hex_93.Thm_WeilConjectures_Etale_generic_flat_normal_baseChange
import Theorems.hex_7d.hex_69.Thm_WeilConjectures_Etale_isDomain_adjoinRoot_X_pow_sub_C

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.formallyUnramified_and_integralClosure_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

set_option maxHeartbeats 300000 in

/-- $S$ is formally unramified over $O_1$ and integrally closed in its generic fibre -/
theorem _root_.solution
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
    [IsDomain A] [IsDiscreteValuationRing A] [IsLocalRing A]
    [IsDomain B] [IsNoetherianRing B] [Algebra.EssFiniteType A B]
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (π : A) (hπ : Irreducible π) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB})
    (hπB0 : πB ≠ 0) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (heB : IsUnit (e : B)) (w : Bˣ)
    (hw : algebraMap A B π = w * πB ^ e)
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Algebra.FormallyUnramified (AdjoinRoot (X ^ (e * d) - C π))
        (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B))) ∧
      Function.Bijective (genericFwd π πB e d w hw) ∧
      ∀ x : Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B))) π),
        IsIntegral (AdjoinRoot (X ^ (e * d) - C π)) x →
          ∃ s : AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
              AdjoinRoot (X ^ e - C (w : B)),
            algebraMap _ (Localization.Away (algebraMap A (AdjoinRoot (X ^ (e * d) - C π) ⊗[
              AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))) π)) s = x := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  set A₁ := AdjoinRoot (X ^ e - C π)
  set O₁ := AdjoinRoot (X ^ (e * d) - C π)
  set B' := AdjoinRoot (X ^ e - C (w : B))
  have hed : 0 < e * d := Nat.mul_pos he hd
  let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ (e * d) hed
  obtain ⟨hbij, hflat, hnorm⟩ :=
    generic_flat_normal_baseChange π hπ πB hπB hπB0 e d he hd heB w hw hsepAB
  refine ⟨formallyUnramified_adjoinRoot_pow_tensor π πB hπB e heB w hw hsepAB d, hbij, ?_⟩
  intro x hx
  have hp0 : algebraMap A O₁ π ≠ 0 := by
    intro h0
    have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (f := X ^ (e * d) - C π)
      (by rw [degree_X_pow_sub_C hed]; exact_mod_cast hed.ne')
    exact hπ.ne_zero (hinj (by rw [map_zero]; exact h0))
  exact exists_eq_of_isIntegral_away hnorm _ hp0 _ (IsScalarTower.algebraMap_apply A O₁ _ π).symm x hx

end WeilConjectures.Etale

end

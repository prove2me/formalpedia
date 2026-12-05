-- Prove2me | solution 1 for WeilConjectures.Etale.flat_and_normal_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T03:46:32.779545+00:00
-- url     : https://prove2.me/submissions/c7985060-cd6f-4cfe-ba60-2493b100453e

import Mathlib
import Theorems.hex_f3.hex_f3.Thm_WeilConjectures_Etale_flat_adjoinRoot_uniformizer
import Theorems.hex_ff.hex_bb.Thm_WeilConjectures_Etale_formallyUnramified_adjoinRoot_pow_tensor
import Theorems.hex_b3.hex_e4.Thm_WeilConjectures_Etale_isDiscreteValuationRing_adjoinRoot_X_pow_sub_C
import Theorems.hex_1d.hex_61.Thm_WeilConjectures_Etale_isDiscreteValuationRing_of_maximalIdeal_eq_span_of_isSMulRegular
import Theorems.hex_af.hex_fc.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootPowMap
import Theorems.hex_a9.hex_e1.Thm_WeilConjectures_Etale_isScalarTower_adjoinRootUniformizerMap
import Theorems.hex_71.hex_03.Thm_WeilConjectures_Etale_under_eq_span_root_of_isMaximal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.flat_and_normal_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct IsLocalRing

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
  (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB}) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
  (hw : algebraMap A B π = w * πB ^ e)

include hπB he hd in

/-- $S$ is flat over $O_1$ with normal local rings at maximal ideals -/
theorem _root_.solution [IsDomain A] [IsDiscreteValuationRing A] [IsLocalRing A]
    [IsDomain B] [IsNoetherianRing B] [Algebra.EssFiniteType A B]
    [(maximalIdeal B).LiesOver (maximalIdeal A)]
    (hπ : Irreducible π) (hπB0 : πB ≠ 0) (heB : IsUnit (e : B))
    (hsepAB : letI := Localization.AtPrime.algebraOfLiesOver (maximalIdeal A) (maximalIdeal B)
      Algebra.IsSeparable (maximalIdeal A).ResidueField (maximalIdeal B).ResidueField) :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Module.Flat (AdjoinRoot (X ^ (e * d) - C π))
        (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B))) ∧
      ∀ (Q : Ideal (AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)]
          AdjoinRoot (X ^ e - C (w : B)))) [Q.IsMaximal],
        IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  set A₁ := AdjoinRoot (X ^ e - C π)
  set O₁ := AdjoinRoot (X ^ (e * d) - C π)
  set B' := AdjoinRoot (X ^ e - C (w : B))
  have hed : 0 < e * d := Nat.mul_pos he hd
  let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ e he
  let _ := isDomain_adjoinRoot_X_pow_sub_C π hπ (e * d) hed
  let _ := isLocalRing_adjoinRoot_X_pow_sub_C π hπ (e * d) hed
  have hflat1 : Module.Flat A₁ B' := flat_adjoinRoot_uniformizer π hπ πB hπB0 e he w hw
  have hflat : Module.Flat O₁ (O₁ ⊗[A₁] B') := inferInstance
  refine ⟨hflat, fun Q _ => ?_⟩
  have hFU : Algebra.FormallyUnramified O₁ (O₁ ⊗[A₁] B') :=
    formallyUnramified_adjoinRoot_pow_tensor π πB hπB e heB w hw hsepAB d
  have hUQ : Algebra.IsUnramifiedAt O₁ Q :=
    Algebra.FormallyUnramified.comp O₁ (O₁ ⊗[A₁] B') _
  have := isScalarTower_adjoinRootUniformizerMap π πB e w hw
  have := isScalarTower_adjoinRootPowMap π e d
  have hB'fin : Module.Finite B B' := (monic_X_pow_sub_C (w : B) he.ne').finite_adjoinRoot
  have : Algebra.EssFiniteType A B' := Algebra.EssFiniteType.comp A B B'
  have : Algebra.EssFiniteType A₁ B' := Algebra.EssFiniteType.of_comp A A₁ B'
  have : Algebra.EssFiniteType O₁ (O₁ ⊗[A₁] B') := inferInstance
  have hund := under_eq_span_root_of_isMaximal π πB hπB e d he hd w hw hπ Q
  let _ := Localization.AtPrime.algebraOfLiesOver (Q.under O₁) Q
  have hm := ((Algebra.isUnramifiedAt_iff_map_eq O₁ (Q.under O₁) Q).1 hUQ).2
  rw [hund, Ideal.map_span, Set.image_singleton] at hm
  have hO : Module.Finite A O₁ := (monic_X_pow_sub_C π hed.ne').finite_adjoinRoot
  have hO1 : Module.Finite A₁ O₁ := Module.Finite.of_restrictScalars_finite A A₁ O₁
  have : IsNoetherianRing B' := IsNoetherianRing.of_finite B B'
  have : IsNoetherianRing (B' ⊗[A₁] O₁) := IsNoetherianRing.of_finite B' _
  have : IsNoetherianRing (O₁ ⊗[A₁] B') :=
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A₁ B' O₁).toRingEquiv
  have hflatQ : Module.Flat O₁ (Localization.AtPrime Q) :=
    Module.Flat.trans O₁ (O₁ ⊗[A₁] B') _
  have hmax := (isDiscreteValuationRing_adjoinRoot_X_pow_sub_C π hπ (e * d) hed).2
  have hirr : Irreducible (AdjoinRoot.root (X ^ (e * d) - C π)) := by
    have := (isDiscreteValuationRing_adjoinRoot_X_pow_sub_C π hπ (e * d) hed).1
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
  have hreg : IsSMulRegular (Localization.AtPrime Q)
      (algebraMap O₁ (Localization.AtPrime Q) (AdjoinRoot.root (X ^ (e * d) - C π))) := by
    have h := Module.IsTorsionFree.isSMulRegular (M := Localization.AtPrime Q)
      (IsRegular.of_ne_zero hirr.ne_zero)
    intro a b hab
    apply h
    simp only [Algebra.smul_def]
    simpa only [smul_eq_mul] using hab
  obtain ⟨hdom, hdvr⟩ := isDiscreteValuationRing_of_maximalIdeal_eq_span_of_isSMulRegular _ hm.symm hreg
  exact ⟨hdom, inferInstance⟩

end WeilConjectures.Etale

end

-- Prove2me | solution 1 for WeilConjectures.Etale.isUnramifiedAt_of_integralClosure_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:45:06.751379+00:00
-- url     : https://prove2.me/submissions/9aa01878-d44e-4f7f-b3c1-635c2304aba0

import Mathlib
import Definitions.hex_ad.hex_3e.Def_WeilConjectures_Etale_IsUnramifiedAtOfIntegralClosureLocalizationDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isUnramifiedAt_of_integralClosure_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

namespace WeilConjectures.Etale

/-- Unramifiedness of an integral closure can be checked after localization -/
theorem _root_.solution
    {R D O P : Type*} [CommRing R] [CommRing D] [CommRing O] [CommRing P] [Algebra R D]
    (M : Submonoid R) [Algebra R O] [IsLocalization M O]
    [Algebra D P] [Algebra O P] [Algebra R P] [IsScalarTower R D P] [IsScalarTower R O P]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) P]
    (Q : Ideal (integralClosure R D)) [Q.IsPrime]
    (hQ : ∀ m ∈ M, algebraMap R (integralClosure R D) m ∉ Q)
    (h : ∀ (Q' : Ideal (integralClosure O P)) [Q'.IsPrime],
      Q'.comap (integralClosureLocalizationMap R D O P) = Q → Algebra.IsUnramifiedAt O Q') :
    Algebra.IsUnramifiedAt R Q := by
  let φ := integralClosureLocalizationMap R D O P
  have hφ : ∀ b, (φ b : P) = algebraMap D P b := fun _ => rfl
  let _ : Algebra (integralClosure R D) (integralClosure O P) := φ.toAlgebra
  have hφalg : ∀ b, algebraMap (integralClosure R D) (integralClosure O P) b = φ b := fun _ => rfl
  have hRW : ∀ r : R, φ (algebraMap R _ r) = algebraMap O _ (algebraMap R O r) := fun r =>
    Subtype.ext (by
      rw [hφ]
      show algebraMap D P (algebraMap R D r) = algebraMap O P (algebraMap R O r)
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R D) M)
      (integralClosure O P) := by
    refine ⟨?_, fun w => ?_, fun {x y} hxy => ?_⟩
    · rintro ⟨_, m, hm, rfl⟩
      rw [hφalg, hRW]
      exact ((IsLocalization.map_units O ⟨m, hm⟩).map _)
    · obtain ⟨⟨m₁, hm₁⟩, h1⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := O) M
        (w : P) w.2
      rw [Submonoid.smul_def] at h1
      obtain ⟨⟨d, ⟨_, m₂, hm₂, rfl⟩⟩, h2⟩ :=
        IsLocalization.surj (Algebra.algebraMapSubmonoid D M) (w : P)
      have h2' : (w : P) * algebraMap R P m₂ = algebraMap D P d := by
        rw [IsScalarTower.algebraMap_apply R D P]; exact h2
      have h3 : IsIntegral R (algebraMap D P (m₁ • d)) := by
        have : algebraMap D P (m₁ • d) = algebraMap R P m₂ * (m₁ • (w : P)) := by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← h2',
            ← IsScalarTower.algebraMap_apply]; ring
        rw [this]; exact isIntegral_algebraMap.mul h1
      obtain ⟨m₃, hm₃, h4⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map (S := D)
        (Sₘ := P) M h3
      refine ⟨⟨⟨m₃ • m₁ • d, h4⟩, ⟨algebraMap R _ (m₃ * m₁ * m₂), m₃ * m₁ * m₂,
        M.mul_mem (M.mul_mem hm₃ hm₁) hm₂, rfl⟩⟩, Subtype.ext ?_⟩
      show (w : P) * (φ (algebraMap R _ (m₃ * m₁ * m₂)) : P) = φ ⟨m₃ • m₁ • d, h4⟩
      rw [hφ, hφ]
      show (w : P) * algebraMap D P (algebraMap R D (m₃ * m₁ * m₂)) = algebraMap D P (m₃ • m₁ • d)
      rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, Algebra.smul_def]
      simp only [map_mul, ← IsScalarTower.algebraMap_apply R D P, ← h2']
      ring
    · have hP : algebraMap D P x = algebraMap D P y := by
        rw [← hφ, ← hφ]; exact congrArg Subtype.val hxy
      obtain ⟨⟨_, m, hm, rfl⟩, hc⟩ :=
        (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid D M) P).1 hP
      exact ⟨⟨algebraMap R _ m, m, hm, rfl⟩, Subtype.ext hc⟩
  let B := integralClosure R D
  let W := integralClosure O P
  have hdisj : Disjoint (Algebra.algebraMapSubmonoid B M : Set B) Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, hm, rfl⟩ hmQ
    exact hQ m hm hmQ
  let Q' : Ideal W := Q.map (algebraMap B W)
  have hQ'p : Q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Algebra.algebraMapSubmonoid B M) W Q ‹_› hdisj
  have hQ'c : Q'.comap (algebraMap B W) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid B M) W ‹_› hdisj
  have hU : Algebra.IsUnramifiedAt O Q' := h Q' hQ'c
  have : Algebra.FormallyUnramified R O := Algebra.FormallyUnramified.of_isLocalization M
  have h1 : Algebra.FormallyUnramified R (Localization.AtPrime Q') :=
    Algebra.FormallyUnramified.comp R O (Localization.AtPrime Q')
  have hloc2 : IsLocalization.AtPrime (Localization.AtPrime Q') (Q'.comap (algebraMap B W)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid B M) (S := W) (T := Localization.AtPrime Q') (p := Q')
  have hpc : (Q'.comap (algebraMap B W)).primeCompl = Q.primeCompl := by
    ext x; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQ'c]
  have : IsLocalization.AtPrime (Localization.AtPrime Q') Q := by
    unfold IsLocalization.AtPrime at hloc2 ⊢; rw [← hpc]; exact hloc2
  have : IsScalarTower R B (Localization.AtPrime Q') := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R W (Localization.AtPrime Q'),
      IsScalarTower.algebraMap_apply B W (Localization.AtPrime Q')]
    refine congrArg _ (Subtype.ext ?_)
    show algebraMap R P r = algebraMap D P (algebraMap R D r)
    exact IsScalarTower.algebraMap_apply R D P r
  let e : Localization.AtPrime Q ≃ₐ[B] Localization.AtPrime Q' :=
    IsLocalization.algEquiv Q.primeCompl _ _
  exact Algebra.FormallyUnramified.of_equiv ((e.restrictScalars R).symm)

end WeilConjectures.Etale

end

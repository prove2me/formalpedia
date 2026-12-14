-- Prove2me | solution 1 for GlobalTheory.exists_dvr_localization_of_minimal_prime
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:43:34.922514+00:00
-- url     : https://prove2.me/submissions/0071bc4b-764a-4b56-a593-b7113cabe21a

import Mathlib
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivOfCenterHeightLeOne
import Definitions.hex_78.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreTail
import Definitions.hex_00.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrLocalizationOfMinimalPrime
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem solution : ∀ {κ : Type} [Field κ] (R : Subring κ)
    [IsNoetherianRing R] [IsIntegrallyClosed R] [IsFractionRing R κ] (Q : Ideal R) [Q.IsPrime],
    Q ≠ ⊥ → (∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p ≤ Q → p = Q) →
    ∃ W : ValuationSubring κ, IsDiscreteValuationRing W ∧ (∀ r : R, (r : κ) ∈ W) ∧
      (∀ r : R, r ∉ Q → (r : κ)⁻¹ ∈ W) ∧ (∀ r : R, r ∈ Q → r ≠ 0 → (r : κ)⁻¹ ∉ W) ∧
      (∀ w ∈ W, ∃ b s : R, s ∉ Q ∧ w = b / s) := by
  intro κ _ R _ _ _ Q _ hQ hmin
  have hS : Q.primeCompl ≤ nonZeroDivisors R := fun s hs =>
    mem_nonZeroDivisors_of_ne_zero (fun h => hs (h ▸ Q.zero_mem))
  let A : Subalgebra R κ := Localization.subalgebra.ofField κ Q.primeCompl hS
  haveI hloc : IsLocalization.AtPrime A Q :=
    Localization.subalgebra.isLocalization_ofField κ Q.primeCompl hS
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing Q.primeCompl A inferInstance
  haveI : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A Q
  haveI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A Q.primeCompl hS
  obtain ⟨q, hqQ, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  have hqA0 : algebraMap R A q ≠ 0 := fun h =>
    hq0 (IsLocalization.injective A hS (by rw [h, map_zero]))
  have hqA : ¬ IsUnit (algebraMap R A q) := fun h =>
    ((IsLocalization.AtPrime.isUnit_to_map_iff A Q q).1 h) hqQ
  have hnf : ¬ IsField A := by
    intro hf
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel hqA0
    exact hqA (IsUnit.of_mul_eq_one b hb)
  have huniq : ∃! P : Ideal A, P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨IsLocalRing.maximalIdeal A, ⟨?_, inferInstance⟩, ?_⟩
    · intro h
      apply hqA0
      have hm : algebraMap R A q ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalRing.mem_maximalIdeal _).2 hqA
      rw [h] at hm
      exact (Submodule.mem_bot _).1 hm
    · rintro P ⟨hP0, hP⟩
      have hmc : Ideal.map (algebraMap R A) (Ideal.comap (algebraMap R A) P) = P :=
        IsLocalization.map_under Q.primeCompl A P
      have hle : Ideal.comap (algebraMap R A) P ≤ Q := by
        intro x hx
        by_contra hxQ
        exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
          ((IsLocalization.AtPrime.isUnit_to_map_iff A Q x).2 hxQ))
      have hne : Ideal.comap (algebraMap R A) P ≠ ⊥ := by
        intro h
        apply hP0
        rw [← hmc, h, Ideal.map_bot]
      have heq := hmin _ (Ideal.comap_isPrime _ _) hne hle
      rw [← hmc, heq]
      exact IsLocalization.AtPrime.map_eq_maximalIdeal Q A
  have tfae := IsDiscreteValuationRing.TFAE A hnf
  have h31 : (IsIntegrallyClosed A ∧ ∃! P : Ideal A, P ≠ ⊥ ∧ P.IsPrime) ↔ ValuationRing A := tfae.out 3 1
  haveI hval : ValuationRing A := h31.1 ⟨inferInstance, huniq⟩
  let W : ValuationSubring κ :=
    { A.toSubring with
      mem_or_inv_mem' := fun x => by
        rcases ValuationRing.isInteger_or_isInteger A x with ⟨a, ha⟩ | ⟨a, ha⟩
        · left
          rw [← ha]
          exact a.2
        · right
          rw [← ha]
          exact a.2 }
  have hW4 : ∀ r : R, r ∈ Q → r ≠ 0 → (r : κ)⁻¹ ∉ W := by
    intro r hrQ hr0 hinv
    have hr0' : (r : κ) ≠ 0 := fun h => hr0 (Subtype.ext h)
    have hu : IsUnit (algebraMap R A r) := by
      refine IsUnit.of_mul_eq_one ⟨(r : κ)⁻¹, hinv⟩ ?_
      apply Subtype.ext
      show (r : κ) * (r : κ)⁻¹ = 1
      exact mul_inv_cancel₀ hr0'
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff A Q r).1 hu) hrQ
  let e : A ≃+* W :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun w => ⟨w.1, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  haveI : IsNoetherianRing W := isNoetherianRing_of_ringEquiv A e
  have hnfW : ¬ IsField W := by
    intro hf
    have hq0' : (⟨(q : κ), A.algebraMap_mem q⟩ : W) ≠ 0 := by
      intro h
      apply hq0
      have h' := congrArg Subtype.val h
      exact Subtype.ext h'
    obtain ⟨b, hb⟩ := hf.mul_inv_cancel hq0'
    have h1' := congrArg Subtype.val hb
    have h1 : (q : κ) * (b : κ) = 1 := h1'
    apply hW4 q hqQ hq0
    rw [← eq_inv_of_mul_eq_one_right h1]
    exact b.2
  have h10 : ValuationRing W ↔ IsDiscreteValuationRing W := (IsDiscreteValuationRing.TFAE W hnfW).out 1 0
  refine ⟨W, h10.1 inferInstance,
    fun r => A.algebraMap_mem r, fun r hr => ?_, hW4, fun w hw => ?_⟩
  · refine ⟨1, r, hr, ?_⟩
    rw [map_one, one_mul]
    rfl
  · obtain ⟨a, s, hs, h⟩ := hw
    exact ⟨a, s, hs, by rw [h, div_eq_mul_inv]; rfl⟩

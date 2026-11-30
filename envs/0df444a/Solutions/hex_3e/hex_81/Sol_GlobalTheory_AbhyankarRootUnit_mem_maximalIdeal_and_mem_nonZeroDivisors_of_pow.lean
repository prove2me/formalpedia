-- Prove2me | solution 1 for GlobalTheory.AbhyankarRootUnit.mem_maximalIdeal_and_mem_nonZeroDivisors_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:58.215335+00:00
-- url     : https://prove2.me/submissions/3c67aa05-27dd-488d-9ea6-f9a1daca8537

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomAlgebraMap
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbhyankarRootMemMaximalIdealNonZeroDivisors
import Theorems.hex_f7.hex_9a.Thm_GlobalTheory_AbhyankarLocal_toNorm_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbhyankarLocal.toNorm_coe



set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.AbhyankarRootUnit
open scoped TensorProduct
namespace GlobalTheory.AbhyankarRootUnit
theorem _root_.solution (S L : Type) [CommRing S] [Field L]
    [Algebra S L] (π : S) (hπL : algebraMap S L π ≠ 0) (e : ℕ) (he : 0 < e) (D : Type)
    [CommRing D] [IsLocalRing D] [Algebra S D] (t : D) (ht : t ^ e = algebraMap S D π)
    (htu : ¬ IsUnit t) (Q : Ideal (integralClosure D (D ⊗[S] L))) [Q.IsMaximal] :
    algebraMap D (Localization.AtPrime Q) t ∈ maximalIdeal (Localization.AtPrime Q) ∧
      algebraMap D (Localization.AtPrime Q) t ∈ nonZeroDivisors (Localization.AtPrime Q) := by
  have htDm : t ∈ maximalIdeal D := htu
  haveI hQmax : (Q.comap (algebraMap D (integralClosure D (D ⊗[S] L)))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
  have hcomap : Q.comap (algebraMap D (integralClosure D (D ⊗[S] L))) = maximalIdeal D :=
    IsLocalRing.eq_maximalIdeal hQmax
  have htQ : algebraMap D (integralClosure D (D ⊗[S] L)) t ∈ Q := by
    rw [← Ideal.mem_comap, hcomap]; exact htDm
  have hsc : algebraMap D (Localization.AtPrime Q) t =
      algebraMap (integralClosure D (D ⊗[S] L)) (Localization.AtPrime Q)
        (algebraMap D (integralClosure D (D ⊗[S] L)) t) :=
    IsScalarTower.algebraMap_apply D (integralClosure D (D ⊗[S] L)) _ t
  refine ⟨?_, ?_⟩
  · rw [hsc, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q]
    exact htQ
  · rw [hsc]
    apply IsLocalization.nonZeroDivisors_le_comap Q.primeCompl (Localization.AtPrime Q)
    have hpow : (algebraMap D (D ⊗[S] L) t) ^ e =
        Algebra.TensorProduct.includeRight (algebraMap S L π) := by
      rw [← map_pow, ht, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one π, Algebra.algebraMap_eq_smul_one π,
        TensorProduct.smul_tmul]
    have hunit : IsUnit (algebraMap D (D ⊗[S] L) t) := by
      rw [← isUnit_pow_iff he.ne', hpow]
      exact (Ne.isUnit hπL).map _
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · apply Subtype.ext
      have h1 := congrArg (fun x : integralClosure D (D ⊗[S] L) => (x : D ⊗[S] L)) hb
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h1
      simpa using hunit.mul_right_eq_zero.1 h1
    · apply Subtype.ext
      have h1 := congrArg (fun x : integralClosure D (D ⊗[S] L) => (x : D ⊗[S] L)) hb
      simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h1
      simpa using hunit.mul_left_eq_zero.1 h1
end GlobalTheory.AbhyankarRootUnit

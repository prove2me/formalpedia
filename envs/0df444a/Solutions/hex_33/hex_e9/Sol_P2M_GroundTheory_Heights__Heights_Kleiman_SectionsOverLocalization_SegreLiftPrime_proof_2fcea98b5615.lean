-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreLiftPrime_proof_2fcea98b5615
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:43:57.581235+00:00
-- url     : https://prove2.me/submissions/a99ceb77-b81f-4744-b8d5-179a2980c3e3

import Mathlib
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_ca.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
import Theorems.hex_e2.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreDeg_injective_of_fst_4f0177800667
import Theorems.hex_29.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isMultiHomog_ad5787161a2c
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime blockWeight)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreLiftPrime
theorem _root_.solution : SegreLiftPrime.Statement := by
  intro F _ K _ _ ι _ W hW
  classical
  have := hW.isPrime
  refine ⟨RingHom.ker_isPrime _, ?_, ?_⟩
  · intro f hf b
    set w := blockWeight (segreIdx ι)
    have hB := fun b' => segreLiftMap_of_isMultiHomog W b'
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) b' f)
    set s : Finset (Unit ⊕ K → ℕ) := insert b (f.support.image (Finsupp.weight w)) with hs
    have hsum : f = ∑ b' ∈ s, weightedHomogeneousComponent w b' f := by
      ext d
      simp only [coeff_sum, coeff_weightedHomogeneousComponent]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_support_iff.mpr hne)))
    have hker : segreLiftMap ι F W f = 0 := hf
    rw [hsum, map_sum, Finset.sum_congr rfl (fun b' _ => (hB b').1)] at hker
    have hcoeff := congrArg (fun p => Polynomial.coeff p (b (Sum.inl ()))) hker
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero]
      at hcoeff
    rw [← Finset.sum_filter, ← map_sum, Ideal.Quotient.eq_zero_iff_mem] at hcoeff
    have hcomp := hW.multiHomog _ hcoeff (segreDeg b)
    have hval : ∀ b' ∈ s.filter (fun b' => b (Sum.inl ()) = b' (Sum.inl ())),
        weightedHomogeneousComponent (blockWeight ι) (segreDeg b)
            (aeval (segreSubstVal (F := F)) (weightedHomogeneousComponent w b' f)) =
          if b' = b then aeval (segreSubstVal (F := F)) (weightedHomogeneousComponent w b' f)
          else 0 := by
      intro b' hb'
      rw [weightedHomogeneousComponent_of_mem
        (by rw [mem_weightedHomogeneousSubmodule]; exact (hB b').2)]
      have h₀ := (Finset.mem_filter.mp hb').2
      by_cases hbb : b' = b
      · subst hbb; simp
      · rw [if_neg hbb, if_neg (fun h => hbb (segreDeg_injective_of_fst h₀.symm h.symm))]
    have hbmem : b ∈ s.filter (fun b' => b (Sum.inl ()) = b' (Sum.inl ())) :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
    rw [map_sum, Finset.sum_congr rfl hval, Finset.sum_ite_eq', if_pos hbmem] at hcomp
    show segreLiftMap ι F W _ = 0
    rw [(hB b).1, (Ideal.Quotient.eq_zero_iff_mem).mpr hcomp, map_zero, zero_mul]
  · intro d
    rcases d with u | k
    · choose c hc using hW.relevant
      refine ⟨c, ?_⟩
      show ¬ segreLiftMap ι F W _ = 0
      rw [segreLiftMap, aeval_X]
      simp only [segreLiftVal, mul_eq_zero, Polynomial.X_ne_zero, false_or, Polynomial.C_eq_zero,
        Ideal.Quotient.eq_zero_iff_mem]
      rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨k, -, hk⟩
      exact hc k hk
    · obtain ⟨i, hi⟩ := hW.relevant k
      refine ⟨i, ?_⟩
      show ¬ segreLiftMap ι F W _ = 0
      rw [segreLiftMap, aeval_X]
      simp only [segreLiftVal, Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hi
end SegreLiftPrime
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

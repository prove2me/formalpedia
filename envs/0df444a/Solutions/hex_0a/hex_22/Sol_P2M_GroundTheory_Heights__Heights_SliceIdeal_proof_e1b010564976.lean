-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceIdeal_proof_e1b010564976
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:41:05.01037+00:00
-- url     : https://prove2.me/submissions/84485932-1ce2-4281-bbb5-7f4dc2a1796d

import Mathlib
import Definitions.hex_44.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceIdeal
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Theorems.hex_84.hex_45.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_isHomogeneous_linForm_2cd30fa0c1a6
import Theorems.hex_04.hex_11.Thm_P2M_GroundTheory_Heights__Heights_SliceIdeal_exists_homogeneous_sub_mem_257639634c84
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_5c.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ChartDehomog_proof_43d0929de030
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_86.hex_42.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_exists_isChowForm_iff_242631feee59
import Theorems.hex_be.hex_37.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_le_ringKrullDim_slice_3b275947c293
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
open scoped nonZeroDivisors
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceIdeal
theorem _root_.solution : SliceIdeal.Statement := by
  intro n k J F ℓ hJ hF hℓ
  have hA : IndefiniteRowSideFullHecke.ComplexSets.IsAffVariety J (k + 1) :=
    (IndefiniteRowSideFullHecke.ComplexSets.exists_isChowForm_iff (e := k) hJ).mp ⟨F, hF⟩
  have hP := hJ.isPrime
  have hdeh : ∀ (G : MvPolynomial (Fin n) ℂ) (d : ℕ), G.IsHomogeneous d →
      G ∈ J ⊔ Ideal.span {linForm ℓ - 1} → G ∈ J :=
    fun G d hG hm => ChartDehomog.proof ℂ n J ℓ G d hP hJ.isHomog hℓ hG hm
  have hspan : Ideal.span {linForm ℓ - 1} ≤ J ⊔ Ideal.span {linForm ℓ - 1} := le_sup_right

  have hprime : (J ⊔ Ideal.span {linForm ℓ - 1}).IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨fun htop => ?_, fun {a b} hab => ?_⟩
    · exact hP.ne_top ((Ideal.eq_top_iff_one J).mpr
        (hdeh 1 0 (isHomogeneous_one _ _) (htop ▸ Submodule.mem_top)))
    obtain ⟨da, A, hA', hAa⟩ := SliceIdeal.exists_homogeneous_sub_mem ℓ a
    obtain ⟨db, B, hB', hBb⟩ := SliceIdeal.exists_homogeneous_sub_mem ℓ b
    have hAB : A * B ∈ J ⊔ Ideal.span {linForm ℓ - 1} := by
      have h : A * B = (A - a) * B + a * (B - b) + a * b := by ring
      rw [h]
      exact Ideal.add_mem _ (Ideal.add_mem _ (hspan (Ideal.mul_mem_right _ _ hAa))
        (hspan (Ideal.mul_mem_left _ _ hBb))) hab
    rcases hP.mem_or_mem (hdeh _ _ (hA'.mul hB') hAB) with h | h
    · left
      have e : a = A - (A - a) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left h) (hspan hAa)
    · right
      have e : b = B - (B - b) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left h) (hspan hBb)
  refine ⟨hprime, le_antisymm ?_ (IndefiniteRowSideFullHecke.ComplexSets.le_ringKrullDim_slice hA hJ.isHomog hℓ), fun u hu hmem =>
    hu (hdeh _ 1 (SliceIdeal.isHomogeneous_linForm u) hmem)⟩

  have hx : Ideal.Quotient.mk J (linForm ℓ - 1) ∈ (MvPolynomial (Fin n) ℂ ⧸ J)⁰ := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hP.ne_top ?_
    have h0 := hJ.isHomog _ (Ideal.Quotient.eq_zero_iff_mem.mp h) 0
    rw [homogeneousComponent_zero] at h0
    have hc : coeff 0 (linForm ℓ - 1) = -1 := by
      simp [linForm, coeff_sum, coeff_C_mul, coeff_X]
    rw [hc, map_neg, map_one, Ideal.neg_mem_iff] at h0
    exact (Ideal.eq_top_iff_one J).mpr h0
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx
  rw [hA.dim] at h1
  have e := DoubleQuot.quotQuotEquivQuotSup J (Ideal.span {linForm ℓ - 1})
  rw [Ideal.map_span, Set.image_singleton] at e
  rw [ringKrullDim_eq_of_ringEquiv e] at h1
  generalize ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ (J ⊔ Ideal.span {linForm ℓ - 1})) = D at h1 ⊢
  induction D using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe b =>
    induction b using ENat.recTopCoe with
    | top =>
      exfalso
      have ht : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_one, ← WithBot.coe_add, top_add]
      rw [ht] at h1
      have h2 : (⊤ : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h1
      exact ENat.natCast_ne_top _ (top_le_iff.mp h2)
    | coe m =>
      have h2 : m + 1 ≤ k + 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : m ≤ k)
end SliceIdeal
end GroundTheory.Heights₂.Heights

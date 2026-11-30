-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isMultiHomog_ad5787161a2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:29.474841+00:00
-- url     : https://prove2.me/submissions/d40627a2-b60f-4b79-b355-d1dab5c4cf85

import Mathlib
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_ca.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
import Theorems.hex_97.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_and_isWeightedHomogeneous_cbb897db87e4
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) (b : Unit ⊕ K → ℕ)
    {f : MRing (segreIdx ι) F} (hf : IsWeightedHomogeneous (blockWeight (segreIdx ι)) f b) :
    segreLiftMap ι F W f = Polynomial.C (Ideal.Quotient.mk W (aeval segreSubstVal f)) *
        Polynomial.X ^ (b (Sum.inl ())) ∧
      IsWeightedHomogeneous (blockWeight ι) (aeval (segreSubstVal (F := F)) f) (segreDeg b) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨by simp, isWeightedHomogeneous_zero _ _ _⟩
  | add p q hp hq ihp ihq =>
    refine ⟨?_, ?_⟩
    · rw [map_add, map_add, map_add, map_add, ihp.1, ihq.1, add_mul]
    · rw [map_add]; exact ihp.2.add ihq.2
  | monomial d r hr =>
    have hb : b (Sum.inl ()) =
        ∑ v ∈ d.support, blockWeight (segreIdx ι) v (Sum.inl ()) * d v := by
      rw [← hr, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
      simp [smul_eq_mul, mul_comm]
    have hdeg : segreDeg b = ∑ v ∈ d.support, d v • segreDeg (blockWeight (segreIdx ι) v) := by
      rw [← hr, Finsupp.weight_apply, Finsupp.sum]
      funext k
      simp [segreDeg, Finset.sum_apply, Finset.sum_add_distrib, mul_add]
    rw [monomial_eq, Finsupp.prod]
    refine ⟨?_, ?_⟩
    · simp only [map_mul, map_prod, map_pow, segreLiftMap, aeval_X, aeval_C]
      rw [Finset.prod_congr rfl (fun v _ => by rw [(segreLiftVal_eq_and_isWeightedHomogeneous W v).1]), hb]
      rw [Finset.prod_congr rfl (fun v _ =>
        show (Polynomial.C (Ideal.Quotient.mk W (segreSubstVal v)) *
            Polynomial.X ^ blockWeight (segreIdx ι) v (Sum.inl ())) ^ d v =
          Polynomial.C (Ideal.Quotient.mk W (segreSubstVal v)) ^ d v *
            Polynomial.X ^ (blockWeight (segreIdx ι) v (Sum.inl ()) * d v) by ring)]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_apply,
        ← Ideal.Quotient.mk_algebraMap]
      ring
    · simp only [map_mul, map_prod, map_pow, aeval_X, aeval_C]
      rw [hdeg]
      refine IsWeightedHomogeneous.C_mul ?_ _
      exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (segreLiftVal_eq_and_isWeightedHomogeneous (F := F) ⊥ v).2.pow _
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

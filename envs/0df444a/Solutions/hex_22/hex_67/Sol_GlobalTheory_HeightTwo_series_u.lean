-- Prove2me | solution 1 for GlobalTheory.HeightTwo.series_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:03.210592+00:00
-- url     : https://prove2.me/submissions/b8cd989a-7a87-43d0-bf1c-f5b839c2b53c

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_37.hex_34.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CurveIntegerMultiplicationSeries
import Definitions.hex_1d.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_USideB
import Definitions.hex_df.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLeStatement
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProductStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPIntegralOfMulIntegralGoodReductionStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormWeierstrassPSubEqOneOfGood
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReduction
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_ad.hex_72.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_mulBy
import Theorems.hex_d6.hex_e4.Thm_Formalism_L2_Th1_C_USideA_cc_mulBy
import Theorems.hex_53.hex_26.Thm_Formalism_L2_Th1_C_USideA_hs_of
import Theorems.hex_d1.hex_d1.Thm_Formalism_L2_Th1_C_USideA_l_ne_zero
import Theorems.hex_f2.hex_cd.Thm_Formalism_L2_Th1_C_USideA_subst_mulBy_l
import Theorems.hex_fb.hex_98.Thm_Formalism_L2_Th1_C_USideA_subst_rescale
import Theorems.hex_e2.hex_a9.Thm_Formalism_L2_Th1_C_USideB_cc_mulBy
import Theorems.hex_43.hex_bb.Thm_Formalism_L2_Th1_C_USideB_hs_of
import Theorems.hex_21.hex_6b.Thm_Formalism_L2_Th1_C_USideB_l_ne_zero
import Theorems.hex_e5.hex_46.Thm_Formalism_L2_Th1_C_USideB_subst_mulBy_l
import Theorems.hex_11.hex_f7.Thm_Formalism_L2_Th1_C_USideB_subst_rescale
import Theorems.hex_9d.hex_07.Thm_Formalism_L2_Th1_C_USideB_subst_wpShift
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HeightTwo
open Formalism.L2.Th1.F Formalism.L2.Th1.F.Taylor Formalism.L2.Th1.C Formalism.L2.Th1.C.USideB Formalism.L2.Th1.C.WeierstrassCurveSeries
variable {K : Type} [Field K]
namespace GlobalTheory.HeightTwo
theorem _root_.solution {σ : Type} {p l linv A : K⟦X⟧} (hL : IsLogPair l linv) (hX : XIsWp p l A 0) (n e : K)
    (S : Finset σ) (a b : σ → K)
    (h : rescale n (wpShift p e) * ∏ P ∈ S, wpShift p (a P) = wpShift p e * ∏ P ∈ S, wpShift p (b P)) :
    (A.subst (mulBy l linv n) - C e * mulBy l linv n ^ 2) * (C (n ^ 2) * ∏ P ∈ S, (A - C (a P) * X ^ 2)) * X ^ 2 =
      mulBy l linv n ^ 2 * ((A - C e * X ^ 2) * ∏ P ∈ S, (A - C (b P) * X ^ 2)) := by
  set v := mulBy l linv n with hv
  have hsl := hs_of hL.1
  have hsv : HasSubst v := hs_of (cc_mulBy hL n)
  have h1 : ∀ x : K, X ^ 2 * subst l (wpShift p x) = (A - C x * X ^ 2) * l ^ 2 := fun x => by
    simpa using subst_wpShift hL.1 hX x
  have h2 := congrArg (substAlgHom hsl) h
  simp only [map_mul, map_prod, coe_substAlgHom] at h2
  rw [subst_rescale hL, ← hv] at h2
  have h3 : v ^ 2 * subst v (subst l (wpShift p e)) = (A.subst v - C e * v ^ 2) * (C n * l) ^ 2 := by
    have := congrArg (subst v) (h1 e)
    have hC : subst v (C e : K⟦X⟧) = (C e : K⟦X⟧) := subst_C _
    rwa [subst_mul hsv, subst_mul hsv, subst_sub hsv, subst_mul hsv, subst_pow hsv, subst_pow hsv, subst_X hsv,
      hC, hv, subst_mulBy_l hL, ← hv] at this
  have h4 : ∀ c : σ → K, (∏ _P ∈ S, (X : K⟦X⟧) ^ 2) * ∏ P ∈ S, subst l (wpShift p (c P)) =
      (∏ P ∈ S, (A - C (c P) * X ^ 2)) * ∏ _P ∈ S, l ^ 2 := fun c => by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun P _ => h1 _
  have hl0 : l ^ 2 * ∏ _P ∈ S, l ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (l_ne_zero hL)) (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (l_ne_zero hL))
  apply mul_right_cancel₀ hl0
  have ha := h4 a
  have hb := h4 b
  have he := h1 e
  rw [map_pow]
  set T := ∏ _P ∈ S, (X : K⟦X⟧) ^ 2
  set Sa := ∏ P ∈ S, subst l (wpShift p (a P))
  set Sb := ∏ P ∈ S, subst l (wpShift p (b P))
  linear_combination (v ^ 2 * X ^ 2 * T) * h2 - X ^ 2 * T * Sa * h3
    - X ^ 2 * ((A.subst v - C e * v ^ 2) * (C n * l) ^ 2) * ha + v ^ 2 * T * Sb * he
    + v ^ 2 * ((A - C e * X ^ 2) * l ^ 2) * hb
end GlobalTheory.HeightTwo

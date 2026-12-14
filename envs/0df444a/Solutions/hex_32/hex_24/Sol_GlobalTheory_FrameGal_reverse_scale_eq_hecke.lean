-- Prove2me | solution 1 for GlobalTheory.FrameGal.reverse_scale_eq_hecke
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:57:24.436535+00:00
-- url     : https://prove2.me/submissions/12c237aa-1c6e-4041-8cbd-1fbf035a62f9

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_e2.hex_f4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ClozelCohomologicalModel_7476d6a11afa0380
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_41.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationOfHyp
import Definitions.hex_50.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOddPrimeGtTwoBounds
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphyStatement
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_e4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStatementOfSmall
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGal
open Polynomial Formalism.L2.Col
variable {K : Type} [Field K]

theorem solution (ι : K ≃+* ℂ) {q n : ℕ} (hq : q ≠ 0) (S : Multiset ℂˣ) (hS : S.card = n) (a : ℕ → K)
    (ha : ∀ k ≤ n, ι (a k) = GlobalTheory.LFun.satEig q n S k) (c : K) :
    ((S.map fun z : ℂˣ => X - C (ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2)))).prod.scaleRoots c).reverse =
      heckePolyOf n q fun k => a k * c ^ k := by
  classical
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hesymm : ∀ (T : Multiset K) (k : ℕ), ι (T.esymm k) = (T.map ι).esymm k := by
    intro T k
    rw [Multiset.esymm, Multiset.esymm, Multiset.powersetCard_map, map_multiset_sum, Multiset.map_map,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl (fun x _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, map_multiset_prod]
  have hpow : ∀ k : ℕ, ((q : ℂ) ^ (((n : ℂ) - 1) / 2)) ^ k =
      (q : ℂ) ^ (k * (k - 1) / 2) * (q : ℂ) ^ (((k : ℂ) * ((n : ℂ) - k)) / 2) := by
    intro k
    have hc : (((k * (k - 1) / 2 : ℕ)) : ℂ) = (k : ℂ) * ((k : ℂ) - 1) / 2 := by
      rw [Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num)]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        simp only [zero_mul, Nat.cast_zero, zero_div]
      · rw [Nat.cast_mul, Nat.cast_sub h, Nat.cast_one, Nat.cast_ofNat]
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_natCast (q : ℂ) (k * (k - 1) / 2), hc,
      ← Complex.cpow_add _ _ hq']
    congr 1
    ring
  have hkey : ∀ k ≤ n, (S.map fun z : ℂˣ => ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2))).esymm k =
      (q : K) ^ (k * (k - 1) / 2) * a k := by
    intro k hk
    apply ι.injective
    rw [hesymm, Multiset.map_map, map_mul, map_pow, map_natCast, ha k hk]
    have hm : Multiset.map (ι ∘ fun z : ℂˣ => ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2))) S =
        (S.map fun b : ℂˣ => (b : ℂ)).map (fun x => ((q : ℂ) ^ (((n : ℂ) - 1) / 2)) • x) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl (fun z _ => ?_)
      rw [Function.comp_apply, Function.comp_apply, RingEquiv.apply_symm_apply, smul_eq_mul, mul_comm]
    rw [hm, ← Multiset.pow_smul_esymm, smul_eq_mul, hpow k, GlobalTheory.LFun.satEig]
    ring
  have hcard : (S.map fun z : ℂˣ => ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2))).card = n := by
    rw [Multiset.card_map, hS]
  have hT : (S.map fun z : ℂˣ => Polynomial.X - Polynomial.C (ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2)))) =
      (S.map fun z : ℂˣ => ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2))).map
        (fun t => Polynomial.X - Polynomial.C t) := by
    rw [Multiset.map_map]
    rfl
  rw [hT]
  generalize (S.map fun z : ℂˣ => ι.symm ((z : ℂ) * (q : ℂ) ^ (((n : ℂ) - 1) / 2))) = T at hkey hcard ⊢
  have hdeg : ((T.map fun t => Polynomial.X - Polynomial.C t).prod).natDegree = n := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  apply Polynomial.ext
  intro i
  rw [Polynomial.coeff_reverse, Polynomial.natDegree_scaleRoots, hdeg]
  unfold Formalism.L2.Col.heckePolyOf
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hi : i ≤ n
  · rw [Polynomial.revAt_le hi, Polynomial.coeff_scaleRoots, hdeg,
      Multiset.prod_X_sub_C_coeff T (by omega : n - i ≤ Multiset.card T), hcard, Nat.sub_sub_self hi,
      if_pos (Finset.mem_range.2 (by omega)), hkey i hi]
    ring
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), Polynomial.coeff_scaleRoots,
      if_neg (fun h => hi (by rw [Finset.mem_range] at h; omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

-- Prove2me | solution 1 for GlobalTheory.AddJet.hur_addC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:54.046784+00:00
-- url     : https://prove2.me/submissions/5ede5ee8-7be1-48a5-abc3-fdb839ce33af

import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_b1.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExponentialSpecification
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_2a.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstZeroOfConstantCoeff
import Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramified
import Theorems.hex_3f.hex_8b.Thm_GlobalTheory_AddJet_mem_ball
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_AddJet_hur_of_simeq0
import Theorems.hex_dd.hex_6c.Thm_GlobalTheory_AddJet_subst_addC
import Theorems.hex_16.hex_6f.Thm_GlobalTheory_AddJet_law_at_exp
import Theorems.hex_da.hex_7e.Thm_GlobalTheory_AddJet_exp_mul_root
import Theorems.hex_61.hex_41.Thm_GlobalTheory_AddJet_constantCoeff_X_fin_three
import Theorems.hex_93.hex_c6.Thm_GlobalTheory_AddJet_dd_first
import Theorems.hex_bf.hex_e9.Thm_GlobalTheory_AddJet_dd_second
import Theorems.hex_c8.hex_90.Thm_P2M_GlobalTheory_AddJet_restr__8bc50b7f0656
import Theorems.hex_8a.hex_2f.Thm_P2M_GlobalTheory_AddJet_conj_dd__12461c74a9cb
import Theorems.hex_fb.hex_68.Thm_GlobalTheory_AddJet_norm_root_sub_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_03.hex_82.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_subst_swap2
import Theorems.hex_d3.hex_6c.Thm_Formalism_L2_KerInert_Jet_constantCoeff_X_fin_three
import Theorems.hex_5b.hex_59.Thm_Formalism_L2_KerInert_Jet_decomp
import Theorems.hex_8c.hex_a7.Thm_Formalism_L2_KerInert_Jet_fc_coeff_pderiv
import Theorems.hex_a9.hex_eb.Thm_Formalism_L2_KerInert_Jet_fc_zero
import Theorems.hex_50.hex_99.Thm_Formalism_L2_KerInert_Jet_hur_X
import Theorems.hex_a7.hex_25.Thm_Formalism_L2_KerInert_Jet_hur_cc
import Theorems.hex_c7.hex_56.Thm_Formalism_L2_KerInert_Jet_hur_pderiv
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_3d.hex_f8.Thm_Formalism_L2_KerInert_Jet_hur_zero
import Theorems.hex_37.hex_8e.Thm_Formalism_L2_Th1_D_FormalExponential_at_variable_C_mul_X
import Theorems.hex_ba.hex_cc.Thm_Formalism_L2_Th1_D_FormalExponential_isMul_root
import Theorems.hex_ee.hex_fc.Thm_Formalism_L2_Th1_D_FormalExponential_norm_eq_one_of_pow
import Theorems.hex_51.hex_58.Thm_Formalism_L2_Th1_D_Pair_cc_ps
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_88.hex_12.Thm_Formalism_L2_Th1_D_Pair_subst2_comp
import Theorems.hex_fc.hex_eb.Thm_Formalism_L2_Th1_D_Pair_subst_first_coboundary_three
import Theorems.hex_69.hex_f8.Thm_Formalism_L2_Th1_D_Pair_subst_swap2
import Theorems.hex_19.hex_52.Thm_Formalism_L2_Th1_D_TorusDerivation_divAB_addC
import Theorems.hex_25.hex_ce.Thm_Formalism_L2_Th1_D_exponential_specification
import Theorems.hex_30.hex_c2.Thm_Formalism_L2_Th1_D_teichmuller_sigma
import Theorems.hex_5b.hex_12.Thm_Formalism_LT_InvIntP_decomp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.AddJet
open MvPowerSeries Formalism.L2.KerInert.Jet Formalism.L2.Th1.D.Pair
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 cob)
open Formalism.L2.Th1.D (expF IsMul addC)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
namespace GlobalTheory.AddJet
theorem _root_.solution (l : ℕ) (σ : K →+* K) (hU : Formalism.InvariantFactorPaths.G7.UnrOK K l σ) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (l ^ 2 - 1)) {F be0 : MvPowerSeries (Fin 2) K}
    (hF : Formalism.InvariantFactorPaths.G7.IsLawOfLog l F) (h1 : Formalism.L2.Th1.D.F1 F be0) (h2 : Formalism.L2.Th1.D.F2 l σ be0) :
    Hur (ball K) (addC l be0) := by
  have hl : 2 ≤ l := hU.1.two_le
  obtain ⟨hF0, -, hcob⟩ := hF
  obtain ⟨hab, hd1, hd2⟩ := h1
  have h0 := (Formalism.L2.Th1.D.exponential_specification K l hl).1
  have e3 : (fun i : Fin 3 => (at1 i (expF K l) : MvPowerSeries (Fin 3) K)) =
      ![at1 0 (expF K l), at1 1 (expF K l), at1 2 (expF K l)] := by
    funext i; fin_cases i <;> rfl
  have c3 : ∀ i : Fin 3, constantCoeff (at1 i (expF K l) : MvPowerSeries (Fin 3) K) = 0 :=
    fun i => constantCoeff_inVar_eq_zero i h0
  have hlaw := law_at_exp l hl hF0 hcob
  have hX01 : constantCoeff (X 0 + X 1 : MvPowerSeries (Fin 3) K) = 0 := by simp
  have hD1 : Hur (ball K) (subst ![(X 0 + X 1 : MvPowerSeries (Fin 3) K), X 2] (addC l be0) -
      subst ![(X 0 : MvPowerSeries (Fin 3) K), X 2] (addC l be0) -
      subst ![(X 1 : MvPowerSeries (Fin 3) K), X 2] (addC l be0)) := by
    have H := hur_of_simeq0 (τ := Fin 3) l hl hd1
    rw [e3, subst_first_coboundary_three hF0 (c3 0) (c3 1) (c3 2), hlaw] at H
    rw [subst_addC l hl hX01 (constantCoeff_X_fin_three 2), subst_addC l hl (constantCoeff_X_fin_three 0) (constantCoeff_X_fin_three 2),
      subst_addC l hl (constantCoeff_X_fin_three 1) (constantCoeff_X_fin_three 2)]
    exact H
  have hD2 : Hur (ball K) (subst ![(X 2 : MvPowerSeries (Fin 3) K), X 0 + X 1] (addC l be0) -
      subst ![(X 2 : MvPowerSeries (Fin 3) K), X 0] (addC l be0) -
      subst ![(X 2 : MvPowerSeries (Fin 3) K), X 1] (addC l be0)) := by
    have H := hur_of_simeq0 (τ := Fin 3) l hl hd2
    rw [e3, subst_first_coboundary_three hF0 (c3 0) (c3 1) (c3 2), hlaw, subst_swap2 (cc_ps hX01 h0) (c3 2),
      subst_swap2 (c3 0) (c3 2), subst_swap2 (c3 1) (c3 2)] at H
    rw [subst_addC l hl (constantCoeff_X_fin_three 2) hX01, subst_addC l hl (constantCoeff_X_fin_three 2) (constantCoeff_X_fin_three 0),
      subst_addC l hl (constantCoeff_X_fin_three 2) (constantCoeff_X_fin_three 1)]
    exact H
  have h00 : Hur (ball K) (pderiv K 0 (pderiv K 0 (addC l be0))) := by
    have H := hur_pderiv _ (hur_pderiv _ hD1 1) 0
    rw [dd_first] at H
    have hb0 : ∀ j, constantCoeff ((![X 0, 0, X 1] : Fin 3 → MvPowerSeries (Fin 2) K) j) = 0 := by
      intro j; fin_cases j <;> simp
    have hb : HasSubst (![X 0, 0, X 1] : Fin 3 → MvPowerSeries (Fin 2) K) :=
      hasSubst_of_constantCoeff_zero hb0
    have := hur_subst (ball K) hb0 (by intro j; fin_cases j <;> simp [hur_X, hur_zero]) H
    rwa [restr' _ _ _ _ (by simp) (by simp) hb0 (by rw [subst_add hb, subst_X hb, subst_X hb]; simp)
      (by rw [subst_X hb]; simp)] at this
  have h11 : Hur (ball K) (pderiv K 1 (pderiv K 1 (addC l be0))) := by
    have H := hur_pderiv _ (hur_pderiv _ hD2 1) 0
    rw [dd_second] at H
    have hb0 : ∀ j, constantCoeff ((![X 1, 0, X 0] : Fin 3 → MvPowerSeries (Fin 2) K) j) = 0 := by
      intro j; fin_cases j <;> simp
    have hb : HasSubst (![X 1, 0, X 0] : Fin 3 → MvPowerSeries (Fin 2) K) :=
      hasSubst_of_constantCoeff_zero hb0
    have := hur_subst (ball K) hb0 (by intro j; fin_cases j <;> simp [hur_X, hur_zero]) H
    rwa [restr' _ _ _ _ (by simp) (by simp) hb0 (by rw [subst_X hb]; simp)
      (by rw [subst_add hb, subst_X hb, subst_X hb]; simp)] at this
  have hζ1 : ζ ^ (l ^ 2 - 1) = 1 := hζ.pow_eq_one
  have hσζ : σ ζ = ζ ^ l := Formalism.L2.Th1.D.teichmuller_sigma K l 2 σ hU (by norm_num) ζ hζ1
  have hζ'1 : (σ ζ) ^ (l ^ 2 - 1) = 1 := by rw [hσζ, ← pow_mul, mul_comm, pow_mul, hζ1, one_pow]
  have hq0 : l * 2 ≤ l * l := Nat.mul_le_mul_left l hl
  have hnζ : ‖ζ‖ = 1 :=
    Formalism.L2.Th1.D.FormalExponential.norm_eq_one_of_pow (by rw [sq]; omega) hζ1
  have hσσ : σ (σ ζ) = ζ := by
    rw [hσζ, map_pow, hσζ, ← pow_mul]
    have : l * l = (l ^ 2 - 1) + 1 := by rw [sq]; omega
    rw [this, pow_succ, hζ1, one_mul]
  have hC := h2 ζ hnζ.le hσσ _ _ (Formalism.L2.Th1.D.FormalExponential.isMul_root hl hζ1)
    (Formalism.L2.Th1.D.FormalExponential.isMul_root hl hζ'1)
  rw [Formalism.L2.Th1.D.FormalExponential.at_variable_C_mul_X, Formalism.L2.Th1.D.FormalExponential.at_variable_C_mul_X] at hC
  have hC' : Simeq (subst ![C ζ * X 0, X 1] be0 - subst ![X 0, C (σ ζ) * X 1] be0 :
      MvPowerSeries (Fin 2) K) 0 := by
    unfold Simeq at hC ⊢
    rwa [sub_zero]
  have H := hur_of_simeq0 (τ := Fin 2) l hl hC'
  have e2 : (fun i : Fin 2 => (at1 i (expF K l) : MvPowerSeries (Fin 2) K)) =
      ![at1 0 (expF K l), at1 1 (expF K l)] := by
    funext i; fin_cases i <;> rfl
  have hs2' : HasSubst ![(at1 0 (expF K l) : MvPowerSeries (Fin 2) K), at1 1 (expF K l)] :=
    hs2 (constantCoeff_inVar_eq_zero _ h0) (constantCoeff_inVar_eq_zero _ h0)
  rw [e2, subst_sub hs2', subst2_comp hs2' (by simp) (by simp),
    subst2_comp hs2' (by simp) (by simp), subst_mul hs2', subst_mul hs2', subst_C, subst_C,
    subst_X hs2', subst_X hs2'] at H
  have hD3 : Hur (ball K) (subst ![C ζ * X 0, X 1] (addC l be0) -
      subst ![X 0, C (σ ζ) * X 1] (addC l be0) : MvPowerSeries (Fin 2) K) := by
    rw [subst_addC l hl (by simp) (by simp), subst_addC l hl (by simp) (by simp),
      exp_mul_root l hl hζ1, exp_mul_root l hl hζ'1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at H
    exact H
  have hlt1 : ‖(l : K)‖ < 1 := by
    rw [hU.2.2.1]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hU.1.one_lt)
  have hsep : ‖ζ - σ ζ‖ = 1 := by rw [hσζ]; exact norm_root_sub_pow l hl hlt1 hζ
  have h01 : constantCoeff (pderiv K 0 (pderiv K 1 (addC l be0))) ∈ ball K := by
    have hc := hur_cc _ (hur_pderiv _ (hur_pderiv _ hD3 1) 0)
    rw [conj_dd', mem_ball, norm_mul, hsep, mul_one] at hc
    exact hc
  have hDiv : DivAB (addC l be0) := Formalism.L2.Th1.D.TorusDerivation.divAB_addC l hab
  intro n
  by_cases hz : n 0 = 0 ∨ n 1 = 0
  · rw [hDiv n hz, mul_zero]
    exact (ball K).zero_mem
  · push_neg at hz
    by_cases h2' : 2 ≤ n 0
    · have e1 := decomp n 0 hz.1
      have hm : (n - Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 ≠ 0 := by simp; omega
      have e2 := decomp (n - Finsupp.single 0 1) 0 hm
      rw [e1, ← fc_coeff_pderiv, e2, ← fc_coeff_pderiv]
      exact h00 _
    · by_cases h2'' : 2 ≤ n 1
      · have e1 := decomp n 1 hz.2
        have hm : (n - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 ≠ 0 := by simp; omega
        have e2 := decomp (n - Finsupp.single 1 1) 1 hm
        rw [e1, ← fc_coeff_pderiv, e2, ← fc_coeff_pderiv]
        exact h11 _
      · have en : n = (0 + Finsupp.single 0 1) + Finsupp.single 1 1 := by
          ext x
          fin_cases x <;> simp <;> omega
        rw [en, ← fc_coeff_pderiv, ← fc_coeff_pderiv, fc_zero, one_mul,
          coeff_zero_eq_constantCoeff_apply]
        exact h01
end GlobalTheory.AddJet

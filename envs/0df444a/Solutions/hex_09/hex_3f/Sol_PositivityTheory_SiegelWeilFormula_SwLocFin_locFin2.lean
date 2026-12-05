-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.locFin2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:12.443574+00:00
-- url     : https://prove2.me/submissions/4ac2415d-0c51-4c7f-8a8b-a86f278a8c37

import Definitions.hex_05.hex_23.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_LocFin2OfX
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Definitions.hex_6a.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ExistsLatticeNormGePow
import Definitions.hex_8a.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_PsiVTrPairAddLeft
import Definitions.hex_2d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_LocFin2
import Theorems.hex_f2.hex_44.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_gramR__75c0945a1f60
import Theorems.hex_a0.hex_6e.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_unitHerm__402b3c82eb13
import Theorems.hex_7b.hex_90.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_invol__92bb412d92e9
import Theorems.hex_b0.hex_5d.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigma_invol__d4d0ec3d6c2a
import Theorems.hex_92.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_OswLocFin_exists_nhds_invariant
import Theorems.hex_f1.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_OswLocFin_measurePreserving_of_addEquiv
import Theorems.hex_8e.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_trPair
import Theorems.hex_a3.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_exists_ballH_sub
import Theorems.hex_94.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isClosed_setP
import Theorems.hex_2f.hex_83.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_ballH
import Theorems.hex_5d.hex_5f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isCompact_perpH
import Theorems.hex_16.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isOpen_ballH
import Theorems.hex_99.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_perpH_subset
import Theorems.hex_b3.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_psiV_trPair_add_left
import Theorems.hex_91.hex_53.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_setP_eq
import Theorems.hex_62.hex_24.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_smul
import Theorems.hex_9b.hex_09.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_herm
import Theorems.hex_50.hex_e2.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_smul_left
import Theorems.hex_60.hex_7d.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_trPair_zero_right
import Theorems.hex_6b.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_uu_eq
import Theorems.hex_c3.hex_57.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_exists_lattice_norm_ge_pow
import Theorems.hex_3a.hex_3c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_exists_scale
import Theorems.hex_08.hex_95.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_LatticeCovolumeGrowth_scH_val
import Theorems.hex_1d.hex_d6.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_cs_one_add
import Theorems.hex_54.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_inv_small
import Theorems.hex_f9.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_isUnit_det_cs
import Theorems.hex_bb.hex_ec.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_measurableSet_Sx
import Theorems.hex_3e.hex_10.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_nM_transpose
import Theorems.hex_53.hex_3e.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_stable
import Theorems.hex_f4.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_chi_add
import Theorems.hex_66.hex_97.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_continuous_chi
import Theorems.hex_15.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_continuous_conjE
import Theorems.hex_f4.hex_71.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_continuous_conjE_symm
import Theorems.hex_21.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_nM_cs
import Theorems.hex_62.hex_6b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_nM_eq
import Theorems.hex_af.hex_a2.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_exists_normPres
import Theorems.hex_45.hex_25.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_expand
import Theorems.hex_d5.hex_35.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_isCompact_ballH
import Theorems.hex_7c.hex_56.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_isOpen_ballH
import Theorems.hex_63.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_mul_le_half_of_small
import Theorems.hex_59.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_nA_trace_le
import Theorems.hex_f8.hex_ff.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_nM_single_le
import Theorems.hex_13.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_setIntegral_comp_eq
import Theorems.hex_23.hex_dc.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trPair_add_right
import Theorems.hex_85.hex_49.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trPair_eq
import Theorems.hex_f2.hex_88.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trPair_lin
import Theorems.hex_f8.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_nM_rowMix_le
import Theorems.hex_a4.hex_af.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_add
import Theorems.hex_c4.hex_b4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_mul
import Theorems.hex_92.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_one
import Theorems.hex_8d.hex_fe.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_rowMix_one_add
import Theorems.hex_cc.hex_64.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_trPair_conj
import Theorems.hex_77.hex_d6.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_lattice_norm
import Theorems.hex_2c.hex_c4.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_nM
import Theorems.hex_30.hex_f5.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_psiV
import Theorems.hex_3b.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_continuous_uu
import Theorems.hex_6a.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_ballM_subset
import Theorems.hex_73.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_bound_nM
import Theorems.hex_23.hex_79.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_isUnit_det
import Theorems.hex_28.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nA_sig
import Theorems.hex_4f.hex_d8.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_mul
import Theorems.hex_ed.hex_cf.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_sig
import Theorems.hex_20.hex_99.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_norm_lt_one
import Theorems.hex_2f.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_ne_one
import Theorems.hex_52.hex_fa.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_psiV_small
import Theorems.hex_30.hex_56.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_trace_ge
import Theorems.hex_ea.hex_2b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_trace_le
import Theorems.hex_b0.hex_f7.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballH
import Theorems.hex_39.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballM
import Theorems.hex_19.hex_09.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isOpen_ballM
import Theorems.hex_bf.hex_04.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_lattice_norm_ge_one
import Theorems.hex_11.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_locFin2_of_X
import Theorems.hex_9c.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_locFinX_of
import Theorems.hex_b8.hex_62.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_measurableSet_ballH
import Theorems.hex_eb.hex_cb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_measurePreserving_of_addEquiv
import Theorems.hex_2a.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_add_le
import Theorems.hex_dd.hex_7a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_smul
import Theorems.hex_4f.hex_4f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_zero
import Theorems.hex_56.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_eq_of_lt
import Theorems.hex_1e.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_add_le
import Theorems.hex_a3.hex_c3.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_eq_zero
import Theorems.hex_8d.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_le_iff
import Theorems.hex_59.hex_9a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_neg
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg
import Theorems.hex_a5.hex_19.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_smul
import Theorems.hex_e4.hex_9b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_zero
import Theorems.hex_03.hex_14.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_norm_psiV
import Theorems.hex_2a.hex_c9.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_add
import Theorems.hex_1d.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_psiV_zero
import Theorems.hex_02.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_uu_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open PositivityTheory.SiegelWeilFormula.SwLocFin.LatticeCovolumeGrowth
open scoped TensorProduct Matrix ENNReal NNReal
theorem convP : ConvP := by
  intro F E _ _ _ _ _ σ M J n ψ v μv νv lam L₁ L₂ Φv g T h
  haveI : lam.IsAddHaarMeasure := h.haar
  haveI : νv.IsAddHaarMeasure := h.sdH.1
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := exists_norm_lt_one (F := F) v
  have hϖne : ϖ ≠ 0 := norm_pos_iff.1 hϖ0
  obtain ⟨R₀, hR₀, hKL⟩ := exists_lattice_norm_ge_pow hϖ0 hϖ1 lam h.co₁ h.co₂
  obtain ⟨k, hk⟩ := exists_scale σ n νv hϖne
  obtain ⟨C, hC⟩ := uu_bound h
  have hnu1 := lattice_norm_ge_one h
  set q : ℝ := ‖ϖ‖⁻¹ with hq
  have hq1 : 1 < q := (one_lt_inv₀ hϖ0).2 hϖ1
  set V := νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀} with hVdef
  have hV : V ≠ ⊤ := (isCompact_ballH R₀).measure_lt_top.ne
  have hstep : ∀ r : ℝ, νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ r * q} =
      k * νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ r} := by
    intro r
    rw [← hk _ (measurableSet_ballH r)]
    refine congrArg νv (Set.ext fun b => ?_)
    show nM v b.1 ≤ r * q ↔ nM v (scH σ n hϖne b).1 ≤ r
    have hs : nM v (scH σ n hϖne b).1 = ‖ϖ‖ * nM v b.1 := by
      rw [scH_val]; exact nM_smul ϖ b.1
    rw [hs, hq, ← div_eq_mul_inv, le_div_iff₀ hϖ0, mul_comm]
  have hball : ∀ j : ℕ, νv {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀ * q ^ j} = (k : ℝ≥0∞) ^ j * V := by
    intro j
    induction j with
    | zero => simp only [pow_zero, mul_one, one_mul]; exact hVdef.symm
    | succ j ih => rw [pow_succ, ← mul_assoc, hstep, ih, pow_succ]; ring
  set σs : ℝ := Real.logb 2 (2 * k + 2) with hσs
  have hσs0 : 0 ≤ σs := Real.logb_nonneg one_lt_two (by linarith [NNReal.coe_nonneg k])
  refine ⟨((M : ℝ) - n) / 2 + σs, fun z hz => ?_⟩
  set s : ℝ := z.re - ((M : ℝ) - n) / 2 with hs
  have hsσ : σs < s := by rw [hs]; linarith
  have hs0 : 0 ≤ s := by linarith
  have h2s : 2 * (k : ℝ) + 2 ≤ 2 ^ s := by
    calc 2 * (k : ℝ) + 2 = 2 ^ σs := (Real.rpow_logb two_pos (by norm_num) (by positivity)).symm
      _ ≤ 2 ^ s := Real.rpow_le_rpow_of_exponent_le one_le_two hsσ.le
  set r : ℝ := (2 : ℝ) ^ (-s) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hrk : r * k < 1 := by
    have h2pos : 0 < (2 : ℝ) ^ s := by positivity
    rw [hrdef, Real.rpow_neg zero_le_two, inv_mul_eq_div, div_lt_one h2pos]
    linarith [NNReal.coe_nonneg k]
  set H : HermR (Fv F v) σ n → ℝ := fun b => nu2 lam L₁ L₂ b.1 ^ (-s) with hH
  have hHc : Continuous H := (continuous_lattice_norm h).rpow_const fun b => Or.inl (by linarith [hnu1 b])
  have hH0 : ∀ b, 0 ≤ H b := fun b => Real.rpow_nonneg (by linarith [hnu1 b]) _
  have hH1 : ∀ b, H b ≤ 1 := fun b => Real.rpow_le_one_of_one_le_of_nonpos (hnu1 b) (by linarith)
  set A : ℕ → Set (HermR (Fv F v) σ n) :=
    fun j => {b | R₀ * q ^ j ≤ nM v b.1 ∧ nM v b.1 ≤ R₀ * q ^ (j + 1)} with hA
  have hm : Measurable fun b : HermR (Fv F v) σ n => nM v b.1 :=
    (show Continuous fun b : HermR (Fv F v) σ n => nM v b.1 from continuous_nM.comp continuous_subtype_val).measurable
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hHA : ∀ j, ∀ b ∈ A j, H b ≤ r ^ j := by
    intro j b hb
    have h2 : (2 : ℝ) ^ j ≤ nu2 lam L₁ L₂ b.1 := hKL j b.1 (hnu1 b) hb.1
    calc H b ≤ ((2 : ℝ) ^ j) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
      _ = r ^ j := by
        rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, mul_comm]
  have hcov : (Set.univ : Set (HermR (Fv F v) σ n)) ⊆ {b | nM v b.1 ≤ R₀} ∪ ⋃ j, A j := by
    intro b _
    by_cases hb : nM v b.1 ≤ R₀
    · exact Or.inl hb
    · push_neg at hb
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := nM v b.1 / R₀) (y := q) ((one_le_div hR₀).2 hb.le) hq1
      refine Or.inr (Set.mem_iUnion.2 ⟨j, ?_, ?_⟩)
      · rw [mul_comm]; exact (le_div_iff₀ hR₀).1 hj1
      · rw [mul_comm]; exact ((div_lt_iff₀ hR₀).1 hj2).le
  have hBint : ∫⁻ b in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, ENNReal.ofReal (H b) ∂νv ≤ V := by
    calc _ ≤ ∫⁻ _ in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, 1 ∂νv :=
          lintegral_mono fun b => ENNReal.ofReal_le_one.2 (hH1 b)
      _ = V := by rw [setLIntegral_const, one_mul]
  have hAint : ∀ j, ∫⁻ b in A j, ENNReal.ofReal (H b) ∂νv ≤ (k : ℝ≥0∞) * V * ENNReal.ofReal (r * k) ^ j := by
    intro j
    calc ∫⁻ b in A j, ENNReal.ofReal (H b) ∂νv ≤ ∫⁻ _ in A j, ENNReal.ofReal (r ^ j) ∂νv :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (hAm j) fun b hb => ENNReal.ofReal_le_ofReal (hHA j b hb))
      _ = ENNReal.ofReal (r ^ j) * νv (A j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (r ^ j) * ((k : ℝ≥0∞) ^ (j + 1) * V) := by
          gcongr
          rw [← hball (j + 1)]
          exact measure_mono fun b hb => hb.2
      _ = (k : ℝ≥0∞) * V * ENNReal.ofReal (r * k) ^ j := by
          rw [ENNReal.ofReal_pow hr0, ENNReal.ofReal_mul hr0, ENNReal.ofReal_coe_nnreal]; ring
  have hx : ENNReal.ofReal (r * k) < 1 := by rw [ENNReal.ofReal_lt_one]; exact hrk
  have hHint : Integrable H νv := by
    refine ⟨hHc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hH0)]
    calc ∫⁻ b, ENNReal.ofReal (H b) ∂νv = ∫⁻ b in Set.univ, ENNReal.ofReal (H b) ∂νv := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ b in {b | nM v b.1 ≤ R₀} ∪ ⋃ j, A j, ENNReal.ofReal (H b) ∂νv := lintegral_mono_set hcov
      _ ≤ ∫⁻ b in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, ENNReal.ofReal (H b) ∂νv +
            ∫⁻ b in ⋃ j, A j, ENNReal.ofReal (H b) ∂νv := lintegral_union_le _ _ _
      _ ≤ ∫⁻ b in {b : HermR (Fv F v) σ n | nM v b.1 ≤ R₀}, ENNReal.ofReal (H b) ∂νv +
            ∑' j, ∫⁻ b in A j, ENNReal.ofReal (H b) ∂νv := add_le_add le_rfl (lintegral_iUnion_le _ _)
      _ ≤ V + ∑' j, (k : ℝ≥0∞) * V * ENNReal.ofReal (r * k) ^ j := add_le_add hBint (ENNReal.tsum_le_tsum hAint)
      _ = V + (k : ℝ≥0∞) * V * (1 - ENNReal.ofReal (r * k))⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨hV.lt_top, ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hV.lt_top) (ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 hx))⟩
  have hf : whI (Fv F v) σ J (psiV F ψ v) μv Φv (nu2 lam L₁ L₂) T.1 z =
      fun b => ((nu2 lam L₁ L₂ b.1 : ℝ) : ℂ) ^ (-(z - ((M : ℂ) - n) / 2)) * uu σ J ψ v μv Φv T b := by
    funext b; simp only [whI, uu, mul_assoc]
  rw [hf]
  refine (hHint.const_mul C).mono' ?_ (Eventually.of_forall fun b => ?_)
  · exact (((Complex.continuous_ofReal.comp (continuous_lattice_norm h)).cpow continuous_const fun b =>
      Complex.ofReal_mem_slitPlane.2 (by linarith [hnu1 b])).mul (continuous_uu h)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hnu1 b])]
    have hre : (-(z - ((M : ℂ) - n) / 2)).re = -s := by
      rw [hs]; simp [Complex.sub_re, Complex.div_ofNat_re]
    rw [hre, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC b) (hH0 b)
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
theorem exists_entry_ge {p q : ℕ} {x : Fin p → Fin q → Fv F v ⊗[F] E} (h : 0 < nM v x) :
    ∃ i j, nM v x ≤ nA v (x i j) := by
  by_contra hne
  push Not at hne
  have h' : ‖(fun i j => crd v (x i j))‖ < nM v x := by
    rw [pi_norm_lt_iff h]
    intro i
    rw [pi_norm_lt_iff h]
    intro j
    exact hne i j
  exact lt_irrefl _ h'
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable (v)
theorem perp_bound (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) (n : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ R : ℝ, 0 < R → ∀ D : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), D ∈ HermR (Fv F v) σ n →
      (∀ b : HermR (Fv F v) σ n, nM v b.1 ≤ R → psiV F ψ v (trPair (Fv F v) b.1 D) = 1) → nM v D ≤ C₀ / R := by
  obtain ⟨y0, hy0⟩ := exists_psiV_ne_one (v := v) hcm hψ
  obtain ⟨c, hc, htr⟩ := exists_trace_ge (E := E) v
  obtain ⟨Cσ, hCσ0, hCσ⟩ := exists_nA_sig v σ
  have hσ : ∀ x, σ (σ x) = x := sigma_invol' σ hcm.2.2.2
  have hy0n : 0 < ‖y0‖ := by
    rw [norm_pos_iff]; rintro rfl; exact hy0 (psiV_zero ψ)
  set C1 : ℝ := max 1 Cσ with hC1
  have hC1pos : 0 < C1 := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨‖y0‖ * C1 / c, by positivity, ?_⟩
  intro R hR D hD hperp
  by_contra hlt
  push Not at hlt
  have hpos : 0 < nM v D := lt_of_le_of_lt (by positivity) hlt
  have key : ‖y0‖ * C1 < c * nM v D * R := by
    rw [div_lt_iff₀ hR, div_lt_iff₀ hc] at hlt; linarith
  obtain ⟨i, j, hij⟩ := exists_entry_ge hpos
  obtain ⟨a', ha'1, ha'2⟩ := htr (D i j)
  set w := Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * D i j) with hw
  have hwpos : c * nM v D ≤ ‖w‖ := le_trans (mul_le_mul_of_nonneg_left hij hc.le) ha'2
  have hcD : 0 < c * nM v D := mul_pos hc hpos
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwpos; linarith
  let X : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := Matrix.of fun a b => if a = j ∧ b = i then a' else 0
  let M : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := X + (X.map (sigR (Fv F v) σ))ᵀ
  let t : Fv F v := y0 / w
  have hX : ∀ a b, nA v (X a b) ≤ 1 := by
    intro a b
    simp only [X, Matrix.of_apply]
    split_ifs
    · exact ha'1
    · rw [nA_zero]; exact zero_le_one
  have hMle : nM v M ≤ C1 := by
    refine (nM_le_iff (v := v) (x := (M : Fin n → Fin n → Fv F v ⊗[F] E)) hC1pos.le).2 ?_
    intro a b
    simp only [M, Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply]
    refine (nA_add_le _ _).trans (max_le ((hX a b).trans (le_max_left _ _)) ?_)
    calc nA v (sigR (Fv F v) σ (X b a)) ≤ Cσ * nA v (X b a) := hCσ _
      _ ≤ Cσ * 1 := mul_le_mul_of_nonneg_left (hX b a) hCσ0
      _ = Cσ := mul_one _
      _ ≤ C1 := le_max_right _ _
  have hM : t • M ∈ HermR (Fv F v) σ n := by
    intro a b
    simp only [M, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply, sigR_smul, map_add,
      sigR_invol' (Fv F v) σ hσ]
    rw [add_comm]
  have hnM : nM v (t • M) ≤ R := by
    have e1 : nM v (t • M) = ‖t‖ * nM v M := nM_smul t M
    rw [e1, norm_div]
    calc ‖y0‖ / ‖w‖ * nM v M ≤ ‖y0‖ / ‖w‖ * C1 := by gcongr
      _ ≤ ‖y0‖ / (c * nM v D) * C1 := by gcongr
      _ ≤ R := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hcD]; linarith
  have hsum : ∑ a, ∑ c, X a c * D c a = a' * D i j := by
    simp [X, Matrix.of_apply, ite_and]
  have hval : trPair (Fv F v) (t • M) D = y0 := by
    rw [trPair_smul_left, trPair_herm σ hσ X D hD, hsum, ← hw]
    exact div_mul_cancel₀ y0 hw0
  have h := hperp ⟨t • M, hM⟩ hnM
  rw [hval] at h
  exact hy0 h
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
open Classical
theorem setIntegral_char_subgroup {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (ν : Measure G) [ν.IsAddRightInvariant] (Λ : AddSubgroup G) (hΛ : MeasurableSet (Λ : Set G))
    (χ : G → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) :
    ∫ x in (Λ : Set G), χ x ∂ν = if ∀ x ∈ Λ, χ x = 1 then ((ν.real Λ : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · rw [setIntegral_congr_fun hΛ (fun x hx => h x hx), setIntegral_const]
    simp
  · push Not at h
    obtain ⟨x0, hx0, hne⟩ := h
    have h3 : ∀ x, (Λ : Set G).indicator χ (x + x0) = χ x0 * (Λ : Set G).indicator χ x := by
      intro x
      simp only [Set.indicator]
      by_cases hx : x ∈ Λ
      · have : x + x0 ∈ Λ := Λ.add_mem hx hx0
        simp only [SetLike.mem_coe, hx, this, if_true, hχ, mul_comm]
      · have : x + x0 ∉ Λ := fun h' => hx (by simpa using Λ.sub_mem h' hx0)
        simp only [SetLike.mem_coe, hx, this, if_false, mul_zero]
    have key : ∫ x in (Λ : Set G), χ x ∂ν = χ x0 * ∫ x in (Λ : Set G), χ x ∂ν := by
      calc ∫ x in (Λ : Set G), χ x ∂ν = ∫ x, (Λ : Set G).indicator χ x ∂ν := (integral_indicator hΛ).symm
        _ = ∫ x, (Λ : Set G).indicator χ (x + x0) ∂ν := (integral_add_right_eq_self _ x0).symm
        _ = ∫ x, χ x0 * (Λ : Set G).indicator χ x ∂ν := by simp_rw [h3]
        _ = χ x0 * ∫ x, (Λ : Set G).indicator χ x ∂ν := integral_const_mul _ _
        _ = χ x0 * ∫ x in (Λ : Set G), χ x ∂ν := by rw [integral_indicator hΛ]
    have : (1 - χ x0) * ∫ x in (Λ : Set G), χ x ∂ν = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd (sub_eq_zero.1 h1).symm hne
    · exact h1
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
variable {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}
theorem setIntegral_uu (h : Hyp σ M J n ψ v μv νv lam L₁ L₂ Φv g T) (R : ℝ) (hR : 0 < R) :
    ∫ b in (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv =
      ((νv.real (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) *
        ∫ Y in setP σ J ψ v (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) T, Φv Y ∂μv := by
  have := h.sdH.1
  have := h.sdW.1
  set Λ := ballH v σ n R hR.le with hΛdef
  have hΛc : IsCompact (Λ : Set (HermR (Fv F v) σ n)) := isCompact_ballH v σ n R hR.le
  have hΛm : MeasurableSet (Λ : Set (HermR (Fv F v) σ n)) := hΛc.isClosed.measurableSet
  have hfin : νv (Λ : Set (HermR (Fv F v) σ n)) < ⊤ := hΛc.measure_lt_top
  haveI : IsFiniteMeasure (νv.restrict (Λ : Set (HermR (Fv F v) σ n))) := isFiniteMeasure_restrict.2 hfin.ne
  let f : HermR (Fv F v) σ n → (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ :=
    fun b Y => Φv Y * psiV F ψ v (trPair (Fv F v) b.1 (gramR (Fv F v) σ J Y - T.1))
  have hΦc : Continuous Φv := h.sb.1.continuous
  have hΦi : Integrable Φv μv := hΦc.integrable_of_hasCompactSupport h.sb.2
  have hψc := continuous_psiV (v := v) h.chr
  have hfc : Continuous (Function.uncurry f) :=
    (hΦc.comp continuous_snd).mul (hψc.comp (continuous_trPair (continuous_subtype_val.comp continuous_fst)
      (((continuous_gramR' σ J).comp continuous_snd).sub continuous_const)))
  have hint : Integrable (Function.uncurry f) ((νv.restrict (Λ : Set (HermR (Fv F v) σ n))).prod μv) := by
    refine Integrable.mono' ((integrable_const (1 : ℂ)).mul_prod hΦi).norm hfc.aestronglyMeasurable ?_
    filter_upwards with p
    simp [f, Function.uncurry, norm_psiV h.chr]
  have hPm : MeasurableSet (setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T) :=
    (isClosed_setP h.chr _ T).measurableSet
  calc ∫ b in (Λ : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv
      = ∫ b in (Λ : Set (HermR (Fv F v) σ n)), ∫ Y, f b Y ∂μv ∂νv := by
        congr 1; funext b; exact uu_eq T b
    _ = ∫ Y, ∫ b in (Λ : Set (HermR (Fv F v) σ n)), f b Y ∂νv ∂μv := integral_integral_swap hint
    _ = ∫ Y, ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) *
          (setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T).indicator Φv Y ∂μv := by
        congr 1; funext Y
        simp only [f]
        rw [integral_const_mul, setIntegral_char_subgroup νv Λ hΛm
          (fun b => psiV F ψ v (trPair (Fv F v) b.1 (gramR (Fv F v) σ J Y - T.1)))
          (fun b b' => psiV_trPair_add_left ψ _ b b')]
        by_cases hP : ∀ b ∈ Λ, psiV F ψ v (trPair (Fv F v) b.1 (gramR (Fv F v) σ J Y - T.1)) = 1
        · rw [if_pos hP, Set.indicator_of_mem (show Y ∈ setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T from
            fun b hb => hP b hb)]
          ring
        · rw [if_neg hP, Set.indicator_of_notMem (show Y ∉ setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T from
            fun h' => hP fun b hb => h' b hb)]
          ring
    _ = ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) *
          ∫ Y in setP σ J ψ v (Λ : Set (HermR (Fv F v) σ n)) T, Φv Y ∂μv := by
        rw [integral_const_mul, integral_indicator hPm]
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {n : ℕ} {ψ : AddChar (AF F) ℂ}
  {v : HeightOneSpectrum (𝓞 F)} {μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E)} {νv : Measure (HermR (Fv F v) σ n)}
  {Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
variable {lam : Measure (Fin n → Fv F v ⊗[F] E)} {L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E)}
  {g : HermR (Fv F v) σ n → ℂ} {T : HermR (Fv F v) σ n}
theorem vol_mul_vol_perp (h : Hyp σ M J n ψ v μv νv lam L₁ L₂ Φv g T) (R : ℝ) (hR : 0 < R) :
    νv.real (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) *
      νv.real (perpH σ ψ v (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n))) = 1 := by
  have := h.sdH.1
  obtain ⟨C₀, hC₀, hperp⟩ := perp_bound v σ h.cm h.chr n
  set Λ := ballH v σ n R hR.le with hΛdef
  have hΛc : IsCompact (Λ : Set (HermR (Fv F v) σ n)) := isCompact_ballH v σ n R hR.le
  have hΛo : IsOpen (Λ : Set (HermR (Fv F v) σ n)) := isOpen_ballH v σ n R hR
  have hΛm : MeasurableSet (Λ : Set (HermR (Fv F v) σ n)) := hΛc.isClosed.measurableSet
  have hPc : IsCompact (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))) := isCompact_perpH h.chr hC₀ hperp R hR
  have hPm : MeasurableSet (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))) := hPc.isClosed.measurableSet
  let Φ0 : HermR (Fv F v) σ n → ℂ := (Λ : Set (HermR (Fv F v) σ n)).indicator (fun _ => 1)
  have hΦ0c : Continuous Φ0 := IsClopen.continuous_indicator ⟨hΛc.isClosed, hΛo⟩ continuous_const
  have hΦ0s : HasCompactSupport Φ0 := HasCompactSupport.intro hΛc (fun x hx => Set.indicator_of_notMem hx _)
  have hhat : (fun y => ∫ x, Φ0 x * psiV F ψ v (pairHerm (Fv F v) σ n x y) ∂νv) =
      (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))).indicator
        (fun _ => ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ)) := by
    funext y
    have e1 : ∫ x, Φ0 x * psiV F ψ v (pairHerm (Fv F v) σ n x y) ∂νv =
        ∫ x in (Λ : Set (HermR (Fv F v) σ n)), psiV F ψ v (trPair (Fv F v) x.1 y.1) ∂νv := by
      rw [← integral_indicator hΛm]
      congr 1; funext x
      simp only [Φ0]
      by_cases hx : x ∈ (Λ : Set (HermR (Fv F v) σ n))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]; rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    rw [e1, setIntegral_char_subgroup νv Λ hΛm (fun x => psiV F ψ v (trPair (Fv F v) x.1 y.1))
      (fun b b' => psiV_trPair_add_left ψ y.1 b b')]
    by_cases hy : ∀ x ∈ Λ, psiV F ψ v (trPair (Fv F v) x.1 y.1) = 1
    · rw [if_pos hy, Set.indicator_of_mem (show y ∈ perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n)) from
        fun b hb => hy b hb)]
    · rw [if_neg hy, Set.indicator_of_notMem (show y ∉ perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n)) from
        fun h' => hy fun b hb => h' b hb)]
  have hint : Integrable (fun y => ∫ x, Φ0 x * psiV F ψ v (pairHerm (Fv F v) σ n x y) ∂νv) νv := by
    rw [hhat]
    exact (integrable_indicator_iff hPm).2 (integrableOn_const hPc.measure_lt_top.ne)
  have key := h.sdH.2 Φ0 hΦ0c hΦ0s hint 0
  have hhat' := congrFun hhat
  simp only [] at key hhat'
  simp only [hhat'] at key
  have h0 : ∀ y : HermR (Fv F v) σ n, psiV F ψ v (pairHerm (Fv F v) σ n y 0) = 1 := by
    intro y
    show psiV F ψ v (trPair (Fv F v) y.1 (0 : HermR (Fv F v) σ n).1) = 1
    rw [AddSubgroup.coe_zero, trPair_zero_right, psiV_zero]
  simp only [h0, mul_one, neg_zero] at key
  have hΦ00 : Φ0 0 = 1 := by
    simp only [Φ0]
    exact Set.indicator_of_mem (show (0 : HermR (Fv F v) σ n) ∈ (Λ : Set (HermR (Fv F v) σ n)) from Λ.zero_mem) _
  rw [integral_indicator hPm, setIntegral_const, hΦ00] at key
  have key' : ((νv.real (perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n))) * νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_mul]; simpa [Complex.real_smul] using key
  rw [mul_comm]
  exact_mod_cast key'
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
  PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open scoped TensorProduct Matrix
theorem dualP : DualP := by
  intro F E _ _ _ _ _ σ M J n ψ v μv νv lam L₁ L₂ Φv g T h
  have := h.sdH.1
  obtain ⟨C₀, hC₀, hperp⟩ := perp_bound v σ h.cm h.chr n
  set B := {S : HermR (Fv F v) σ n | IsUnit (S : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)).det} with hBdef
  have hBo : IsOpen B := isOpen_unitHerm' σ n
  have hTB : T ∈ B := h.unit
  have hgc : ContinuousAt g T := (h.dens.1).continuousAt (hBo.mem_nhds hTB)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : {S | S ∈ B ∧ g S ∈ Metric.ball (g T) (ε / 2)} ∈ 𝓝 T :=
    Filter.inter_mem (hBo.mem_nhds hTB) (hgc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε)))
  obtain ⟨r, hr, hsub⟩ := exists_ballH_sub hU
  refine ⟨max 1 (C₀ / r), fun R hR => ?_⟩
  have hR1 : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hR)
  have hCr : C₀ / R ≤ r := by
    rw [div_le_iff₀ hR1]
    have := (div_le_iff₀ hr).1 (le_trans (le_max_right _ _) hR)
    linarith
  set Λ := ballH v σ n R hR1.le with hΛdef
  set P := perpH σ ψ v (Λ : Set (HermR (Fv F v) σ n)) with hPdef
  set C := {S : HermR (Fv F v) σ n | S - T ∈ P} with hCdef
  have hCsub : ∀ S ∈ C, S ∈ B ∧ g S ∈ Metric.ball (g T) (ε / 2) := fun S hS =>
    hsub S ((perpH_subset hC₀ hperp R hR1 hS).trans hCr)
  have hPc : IsCompact P := isCompact_perpH h.chr hC₀ hperp R hR1
  have hCc : IsCompact C := by
    have : C = (fun S => S - T) ⁻¹' P := rfl
    rw [this]; exact (Homeomorph.subRight T).isCompact_preimage.2 hPc
  have hνC : νv.real C = νv.real P := by
    have : C = (fun S => S + (-T)) ⁻¹' P := by ext S; simp [C, sub_eq_add_neg]
    simp only [Measure.real]
    rw [this, measure_preimage_add_right]
  have hvol : νv.real (Λ : Set (HermR (Fv F v) σ n)) * νv.real P = 1 := vol_mul_vol_perp h R hR1
  have hdens := h.dens.2 C hCc (fun S hS => (hCsub S hS).1)
  have hval : ∫ b in (Λ : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv =
      ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) * ∫ b in C, g b ∂νv := by
    rw [setIntegral_uu h R hR1, setP_eq h, hdens]
  have hgi : IntegrableOn g C νv :=
    (h.dens.1.mono (fun S hS => (hCsub S hS).1)).integrableOn_compact hCc
  have hci : IntegrableOn (fun _ => g T) C νv := integrableOn_const hCc.measure_lt_top.ne
  have hdiff : ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) * ∫ b in C, g b ∂νv - g T =
      ((νv.real (Λ : Set (HermR (Fv F v) σ n)) : ℝ) : ℂ) * ∫ b in C, (g b - g T) ∂νv := by
    rw [integral_sub hgi hci, setIntegral_const, mul_sub, hνC, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, hvol, Complex.ofReal_one, one_mul]
  have hbound : ‖∫ b in C, (g b - g T) ∂νv‖ ≤ ε / 2 * νv.real C := by
    refine norm_setIntegral_le_of_norm_le_const hCc.measure_lt_top (fun S hS => ?_)
    have := (hCsub S hS).2
    rw [Metric.mem_ball, dist_eq_norm] at this
    exact this.le
  rw [dist_eq_norm]
  show ‖∫ b in (Λ : Set (HermR (Fv F v) σ n)), uu σ J ψ v μv Φv T b ∂νv - g T‖ < ε
  rw [hval, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg]
  calc νv.real (Λ : Set (HermR (Fv F v) σ n)) * ‖∫ b in C, (g b - g T) ∂νv‖
      ≤ νv.real (Λ : Set (HermR (Fv F v) σ n)) * (ε / 2 * νv.real C) :=
        mul_le_mul_of_nonneg_left hbound measureReal_nonneg
    _ = ε / 2 * (νv.real (Λ : Set (HermR (Fv F v) σ n)) * νv.real P) := by rw [hνC]; ring
    _ = ε / 2 := by rw [hvol, mul_one]
    _ < ε := half_lt_self hε
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem avg_zero {H V : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology H]
    [SecondCountableTopology V]
    (ν : Measure H) (m : Measure V) [SFinite ν] [SFinite m] (U : Set V) (S : Set H) (f : H → ℂ) (χ : H → V → ℂ)
    (φ : V → H → H) (hU0 : m U ≠ 0) (hUf : m U ≠ ⊤)
    (hφ : ∀ x ∈ U, ∫ b in S, f (φ x b) ∂ν = ∫ b in S, f b ∂ν)
    (hfφ : ∀ x ∈ U, ∀ b ∈ S, f (φ x b) = f b * χ b x)
    (hχ0 : ∀ b ∈ S, ∫ x in U, χ b x ∂m = 0) (hχ1 : ∀ b x, ‖χ b x‖ ≤ 1)
    (hχc : Continuous fun p : V × H => χ p.2 p.1) (hSm : MeasurableSet S) (hUm : MeasurableSet U) :
    ∫ b in S, f b ∂ν = 0 := by
  by_cases hf : IntegrableOn f S ν
  swap
  · exact integral_undef hf
  have hfin : IsFiniteMeasure (m.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hUf⟩

  have step1 : ∀ x ∈ U, ∫ b in S, f b ∂ν = ∫ b in S, f b * χ b x ∂ν := by
    intro x hx
    rw [← hφ x hx]
    exact setIntegral_congr_fun hSm fun b hb => hfφ x hx b hb

  have hint : Integrable (Function.uncurry fun (x : V) (b : H) => f b * χ b x) ((m.restrict U).prod (ν.restrict S)) := by
    have h1 : Integrable (fun p : V × H => (1 : ℂ) * f p.2) ((m.restrict U).prod (ν.restrict S)) :=
      (integrable_const (1 : ℂ)).mul_prod hf
    refine h1.mono ?_ ?_
    · refine (hf.aestronglyMeasurable.comp_snd).mul ?_
      exact hχc.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      show ‖f p.2 * χ p.2 p.1‖ ≤ ‖(1 : ℂ) * f p.2‖
      rw [one_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 _ _)
  have step2 : ∫ x in U, (∫ b in S, f b ∂ν) ∂m = ∫ x in U, (∫ b in S, f b * χ b x ∂ν) ∂m :=
    setIntegral_congr_fun hUm fun x hx => step1 x hx
  rw [integral_integral_swap hint] at step2
  have step3 : ∫ b in S, (∫ x in U, f b * χ b x ∂m) ∂ν = 0 := by
    have : ∀ b ∈ S, ∫ x in U, f b * χ b x ∂m = 0 := fun b hb => by rw [integral_const_mul, hχ0 b hb, mul_zero]
    rw [setIntegral_congr_fun hSm this, integral_zero]
  rw [step3, setIntegral_const, smul_eq_zero] at step2
  rcases step2 with h | h
  · exfalso; simp [Measure.real, ENNReal.toReal_eq_zero_iff, hU0, hUf] at h
  · exact h
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
variable (v)
theorem exists_inv (n : ℕ) : ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r →
    ∃ x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), (1 + x) * (1 + x') = 1 ∧ (1 + x') * (1 + x) = 1 ∧
      nM v x' ≤ nM v x := by
  obtain ⟨r₀, hr₀, hdet⟩ := exists_isUnit_det (E := E) v n
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  refine ⟨min r₀ (1 / (2 * (Cm + 1))), by positivity, fun x hx => ?_⟩
  have hu := hdet x (hx.trans (min_le_left _ _))
  have hsm : Cm * nM v x ≤ 1 / 2 := mul_le_half_of_small hCm (hx.trans (min_le_right _ _)) (nM_nonneg x)
  obtain ⟨x', hx'⟩ : ∃ x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), x' = (1 + x)⁻¹ - 1 := ⟨_, rfl⟩
  have h1 : (1 + x) * (1 + x') = 1 := by rw [hx', add_sub_cancel, Matrix.mul_nonsing_inv _ hu]
  have h1' : (1 + x') * (1 + x) = 1 := by rw [hx', add_sub_cancel, Matrix.nonsing_inv_mul _ hu]
  refine ⟨x', h1, h1', ?_⟩
  clear hx'
  have h3 : x' + (x + x * x') = 0 := by
    have h5 := h1
    simp only [add_mul, one_mul, mul_add, mul_one] at h5
    rw [add_assoc] at h5
    have h6 := add_eq_left.1 h5
    rw [← h6]; abel
  have h7 : x' = -(x + x * x') := eq_neg_of_add_eq_zero_left h3
  have h4 : nM v x' = nM v (x + x * x') := by
    conv_lhs => rw [h7]
    exact nMm_neg _
  have e1 : nM v (x + x * x') ≤ max (nM v x) (nM v (x * x')) := nMm_add_le x (x * x')
  have e2 : nM v (x * x') ≤ Cm * nM v x * nM v x' := hm x x'
  have hle : nM v x' ≤ max (nM v x) (Cm * nM v x * nM v x') :=
    h4.le.trans (e1.trans (max_le_max le_rfl e2))
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < nM v x' := lt_of_le_of_lt (nM_nonneg x) hlt
  rcases le_max_iff.1 hle with h | h
  · linarith
  · have : Cm * nM v x * nM v x' ≤ 1 / 2 * nM v x' := mul_le_mul_of_nonneg_right hsm hpos.le
    linarith
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
variable (v)
theorem exists_nontriv (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {ψ : AddChar (AF F) ℂ} (hψ : IsCharAF F ψ) {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (hT : IsUnit T.det) :
    ∃ C > 0, ∀ b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), 0 < nM v b → ∀ r : ℝ, C ≤ r * nM v b →
      ∃ x₀ : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x₀ ≤ r ∧
        psiV F ψ v (-Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T * b * x₀))) ≠ 1 := by
  obtain ⟨y₀, hy₀⟩ := exists_psiV_ne_one (v := v) hcm hψ
  obtain ⟨c, hc, htr⟩ := exists_trace_ge (E := E) v
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  obtain ⟨Ti, hTi'⟩ : ∃ Ti : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), Ti * T = 1 := ⟨T⁻¹, Matrix.nonsing_inv_mul _ hT⟩
  have hy0 : y₀ ≠ 0 := by rintro rfl; exact hy₀ (psiV_zero ψ)
  have hny0 : 0 < ‖y₀‖ := norm_pos_iff.2 hy0
  have hTi := nM_nonneg (v := v) Ti
  have hCT : 0 < Cm * nM v Ti + 1 := by have := mul_nonneg hCm hTi; linarith
  have hC0 : 0 < ‖y₀‖ * (Cm * nM v Ti + 1) / c := div_pos (mul_pos hny0 hCT) hc
  refine ⟨‖y₀‖ * (Cm * nM v Ti + 1) / c, hC0, fun b hb r hr => ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), T * b = Y := ⟨_, rfl⟩
  have hTb0 := nM_nonneg (v := v) Y
  have hTb : nM v b ≤ (Cm * nM v Ti + 1) * nM v Y := by
    have e : Ti * Y = b := by rw [← hY, ← Matrix.mul_assoc, hTi', Matrix.one_mul]
    have h1 : nM v (Ti * Y) ≤ Cm * nM v Ti * nM v Y := hm _ _
    rw [e] at h1
    nlinarith
  have hpos : 0 < nM v Y := by
    by_contra h
    have h0 : nM v Y = 0 := le_antisymm (not_lt.1 h) hTb0
    rw [h0, mul_zero] at hTb
    linarith
  rw [hY]
  obtain ⟨i, j, hij⟩ := exists_nM_eq Y hpos
  obtain ⟨a', ha', hge⟩ := htr (Y i j)
  rw [hij] at hge
  have hτpos : 0 < ‖Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * Y i j)‖ :=
    lt_of_lt_of_le (mul_pos hc hpos) hge
  have hτ : Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * Y i j) ≠ 0 := norm_pos_iff.1 hτpos
  obtain ⟨τ, hτdef⟩ : ∃ τ, Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (a' * Y i j) = τ := ⟨_, rfl⟩
  rw [hτdef] at hτpos hτ hge
  refine ⟨Matrix.single j i ((-y₀ / τ) • a'), ?_, ?_⟩
  · refine (nM_single_le j i _).trans ?_
    rw [nA_smul, norm_div, norm_neg]
    have h1 : ‖y₀‖ / ‖τ‖ * nA v a' ≤ ‖y₀‖ / ‖τ‖ := mul_le_of_le_one_right (div_nonneg hny0.le hτpos.le) ha'
    refine h1.trans ?_
    rw [div_le_iff₀ hτpos]
    have k2 : ‖y₀‖ * (Cm * nM v Ti + 1) ≤ r * nM v b * c := by
      rw [div_le_iff₀ hc] at hr; linarith
    have hr0 : 0 ≤ r := by
      by_contra h
      have : r * nM v b < 0 := mul_neg_of_neg_of_pos (not_le.1 h) hb
      linarith
    have k3 : r * nM v b * c ≤ r * ((Cm * nM v Ti + 1) * nM v Y) * c := by gcongr
    have k4 : ‖y₀‖ ≤ r * nM v Y * c := by
      have : ‖y₀‖ * (Cm * nM v Ti + 1) ≤ (r * nM v Y * c) * (Cm * nM v Ti + 1) := by nlinarith
      exact le_of_mul_le_mul_right this hCT
    calc ‖y₀‖ ≤ r * (c * nM v Y) := by linarith
      _ ≤ r * ‖τ‖ := mul_le_mul_of_nonneg_left hge hr0
  · have htrace : Matrix.trace (Y * Matrix.single j i ((-y₀ / τ) • a')) = Y i j * ((-y₀ / τ) • a') := by
      rw [Matrix.trace_mul_single]; simp [mul_comm]
    rw [htrace, mul_smul_comm, map_smul, mul_comm (Y i j) a', hτdef, smul_eq_mul,
      div_mul_cancel₀ _ hτ, neg_neg]
    exact hy₀
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
variable (v)
theorem exists_quad (σ : E →ₐ[F] E) {n : ℕ} (T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    ∃ C, 0 ≤ C ∧ ∀ x b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E),
      ‖trPair (Fv F v) T (cs σ x * b * x)‖ ≤ C * nM v x ^ 2 * nM v b := by
  obtain ⟨Cm, hCm, hm⟩ := exists_nM_mul (E := E) v n n n
  obtain ⟨Cs, hCs, hs⟩ := exists_nM_cs v σ n n
  obtain ⟨Ct, hCt, ht⟩ := exists_trace_le v (E := E)
  have hc2 : 0 ≤ ‖algebraMap F (Fv F v) (1 / 2)‖ := norm_nonneg _
  have hT := nM_nonneg (v := v) T
  refine ⟨‖algebraMap F (Fv F v) (1 / 2)‖ * Ct * Cm * nM v T * (Cm * Cm * Cs),
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc2 hCt) hCm) hT) (by positivity), fun x b => ?_⟩
  have ha := nM_nonneg (v := v) x
  have hb := nM_nonneg (v := v) b
  have q1 : nM v (cs σ x * b) ≤ Cm * (Cs * nM v x) * nM v b :=
    (hm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs x) hCm) hb)
  have q2 : nM v (cs σ x * b * x) ≤ Cm * (Cm * (Cs * nM v x) * nM v b) * nM v x :=
    (hm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q1 hCm) ha)
  have e1 := ht (Matrix.trace (T * (cs σ x * b * x)))
  have e2 := nA_trace_le (v := v) (T * (cs σ x * b * x))
  have e3 := hm T (cs σ x * b * x)
  rw [trPair_eq, norm_mul]
  generalize ‖Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T * (cs σ x * b * x)))‖ = tt at *
  generalize nA v (Matrix.trace (T * (cs σ x * b * x))) = ta at *
  generalize nM v (T * (cs σ x * b * x)) = tm at *
  generalize nM v (cs σ x * b * x) = tq at *
  generalize nM v (cs σ x * b) = tb at *
  generalize nM v x = a at *
  generalize nM v b = β at *
  generalize nM v T = τ at *
  generalize ‖algebraMap F (Fv F v) (1 / 2)‖ = c2 at *
  have k1 : tt ≤ Ct * (Cm * τ * tq) := e1.trans (mul_le_mul_of_nonneg_left (e2.trans e3) hCt)
  have k2 : Cm * τ * tq ≤ Cm * τ * (Cm * (Cm * (Cs * a) * β) * a) := mul_le_mul_of_nonneg_left q2 (by positivity)
  have k3 : tt ≤ Ct * (Cm * τ * (Cm * (Cm * (Cs * a) * β) * a)) := k1.trans (mul_le_mul_of_nonneg_left k2 hCt)
  calc c2 * tt ≤ c2 * (Ct * (Cm * τ * (Cm * (Cm * (Cs * a) * β) * a))) := mul_le_mul_of_nonneg_left k3 hc2
    _ = c2 * Ct * Cm * τ * (Cm * Cm * Cs) * a ^ 2 * β := by ring
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem setIntegral_char_eq_zero {V : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]
    (m : Measure V) [m.IsAddLeftInvariant] (U : AddSubgroup V) (hU : MeasurableSet (U : Set V))
    (χ : V → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) {x₀ : V} (hx₀ : x₀ ∈ U) (hne : χ x₀ ≠ 1) :
    ∫ x in (U : Set V), χ x ∂m = 0 := by
  have key : ∫ x in (U : Set V), χ x ∂m = χ x₀ * ∫ x in (U : Set V), χ x ∂m := by
    rw [← integral_indicator hU]
    conv_lhs => rw [← integral_add_left_eq_self _ x₀]
    rw [← integral_const_mul]
    congr 1; ext x
    by_cases hx : x ∈ U
    · have : x₀ + x ∈ U := U.add_mem hx₀ hx
      rw [Set.indicator_of_mem (show x₀ + x ∈ (U : Set V) from this), Set.indicator_of_mem (show x ∈ (U : Set V) from hx), hχ]
    · have : x₀ + x ∉ U := fun h => hx (by simpa using U.sub_mem h hx₀)
      rw [Set.indicator_of_notMem (show x₀ + x ∉ (U : Set V) from this), Set.indicator_of_notMem (show x ∉ (U : Set V) from hx), mul_zero]
  have h1 : (1 - χ x₀) * ∫ x in (U : Set V), χ x ∂m = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem setIntegral_conj (hcm : IsCMExt F E σ) {n : ℕ} (νv : Measure (HermR (Fv F v) σ n)) [νv.IsAddHaarMeasure]
    (x x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (h1 : (1 + x) * (1 + x') = 1) (h2 : (1 + x') * (1 + x) = 1)
    (hpres : ∀ b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v (conjM σ (1 + x) b) = nM v b)
    (P : ℝ → Prop) (hSm : MeasurableSet {b : HermR (Fv F v) σ n | P (nM v b.1)}) (f : HermR (Fv F v) σ n → ℂ) :
    ∫ b in {b : HermR (Fv F v) σ n | P (nM v b.1)}, f (conjE hcm (1 + x) (1 + x') h1 h2 b) ∂νv =
      ∫ b in {b : HermR (Fv F v) σ n | P (nM v b.1)}, f b ∂νv := by
  set e := conjE hcm (1 + x) (1 + x') h1 h2
  have hc := continuous_conjE hcm (1 + x) (1 + x') h1 h2
  have hc' := continuous_conjE_symm hcm (1 + x) (1 + x') h1 h2
  let eh : HermR (Fv F v) σ n ≃ₜ HermR (Fv F v) σ n :=
    { toEquiv := e.toEquiv, continuous_toFun := hc, continuous_invFun := hc' }
  have hn : ∀ b : HermR (Fv F v) σ n, nM v (e b).1 = nM v b.1 := fun b => hpres b.1
  have hB : e ⁻¹' {b : HermR (Fv F v) σ n | nM v b.1 ≤ 1} = {b | nM v b.1 ≤ 1} := by
    ext b; simp only [Set.mem_preimage, Set.mem_setOf_eq]; rw [hn]
  have hmp : MeasurePreserving e νv νv := measurePreserving_of_addEquiv νv e hc hc' _ (isCompact_ballH n 1)
    (by rw [(isOpen_ballH n one_pos).interior_eq]; exact ⟨0, (le_of_eq nM_zero).trans zero_le_one⟩) hB
  have hS : e ⁻¹' {b : HermR (Fv F v) σ n | P (nM v b.1)} = {b | P (nM v b.1)} := by
    ext b; simp only [Set.mem_preimage, Set.mem_setOf_eq]; rw [hn]
  exact setIntegral_comp_eq νv eh.toMeasurableEquiv hmp _ hSm hS f
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem trPair_conj (hcm : IsCMExt F E σ) {n : ℕ} (T b : HermR (Fv F v) σ n) (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    trPair (Fv F v) T.1 (conjM σ (1 + x) b.1) = trPair (Fv F v) T.1 b.1 +
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T.1 * b.1 * x)) + trPair (Fv F v) T.1 (cs σ x * b.1 * x) := by
  rw [conjM, expand, trPair_add_right, trPair_add_right, trPair_lin hcm]
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem jtR_conj_inv' (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M n : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (ψR : Fv F v → ℂ) (μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    [μv.IsAddHaarMeasure] (Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (hΦ : IsSB Φv) :
    ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r → ∀ b b' : HermR (Fv F v) σ n,
      (b' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = ((1 + x).map (sigR (Fv F v) σ))ᵀ * b * (1 + x) →
      jtR (Fv F v) σ J ψR μv Φv b' = jtR (Fv F v) σ J ψR μv Φv b := by
  classical
  obtain ⟨C1, hC1, hmul⟩ := exists_nM_mul v (E := E) n n M
  obtain ⟨Cs, hCs, hsig⟩ := exists_nM_sig v σ n n
  obtain ⟨U, hU, hinvU⟩ := PositivityTheory.SiegelWeilFormula.OswLocFin.exists_nhds_invariant hΦ
  obtain ⟨ρ, hρ, hball⟩ := exists_ballM_subset (v := v) (p := n) (q := M) hU
  obtain ⟨R0, hR0⟩ := exists_bound_nM (v := v) (p := n) (q := M) hΦ.2.isCompact
  obtain ⟨r0, hr0, hdet⟩ := exists_isUnit_det v (E := E) n
  set R : ℝ := max R0 1 with hRdef
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K : ℝ := C1 * Cs + 1 with hKdef
  have hKpos : 0 < K := by positivity
  refine ⟨min r0 (min (1 / (2 * K)) (ρ / (K * R))), lt_min hr0 (lt_min (by positivity) (by positivity)), ?_⟩
  intro x hx b b' hb'
  have hx0 : nM v x ≤ r0 := hx.trans (min_le_left _ _)
  have hx1 : nM v x ≤ 1 / (2 * K) := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx2 : nM v x ≤ ρ / (K * R) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))
  set x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := x.map (sigR (Fv F v) σ) with hx'def
  set C : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := (1 + x).map (sigR (Fv F v) σ) with hCdef
  have hC : C = 1 + x' := by
    rw [hCdef, hx'def, Matrix.map_add _ (fun a b => map_add _ a b), Matrix.map_one _ (map_zero _) (map_one _)]
  have hnx' : nM v x' ≤ Cs * nM v x := hsig x
  have hsmall : C1 * nM v x' ≤ 1 / 2 := by
    have h1 : C1 * nM v x' ≤ C1 * Cs * nM v x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnx' hC1
    have h2 : C1 * Cs * nM v x ≤ C1 * Cs * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hx1 (by positivity)
    have h3 : C1 * Cs * (1 / (2 * K)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hsmall2 : C1 * nM v x' * R ≤ ρ := by
    have h1 : C1 * nM v x' ≤ C1 * Cs * nM v x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnx' hC1
    have h2 : C1 * Cs * nM v x ≤ C1 * Cs * (ρ / (K * R)) := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have h3 : C1 * Cs * (ρ / (K * R)) * R ≤ ρ := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : C1 * Cs ≤ K := by rw [hKdef]; linarith
      nlinarith [mul_le_mul_of_nonneg_right this (le_of_lt (mul_pos hρ hRpos))]
    calc C1 * nM v x' * R ≤ C1 * Cs * (ρ / (K * R)) * R :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hRpos.le
      _ ≤ ρ := h3

  have hnorm : ∀ Y : Fin n → Fin M → Fv F v ⊗[F] E, nM v (rowMix C Y) = nM v Y := by
    intro Y
    rw [hC, rowMix_one_add]
    by_cases hY : Y = 0
    · subst hY
      have : rowMix x' (0 : Fin n → Fin M → Fv F v ⊗[F] E) = 0 := by funext c i; simp [rowMix]
      rw [this, add_zero]
    · have hpos : 0 < nM v Y := lt_of_le_of_ne (nM_nonneg Y) (fun h => hY (nM_eq_zero.1 h.symm))
      refine nM_add_eq_of_lt ?_
      calc nM v (rowMix x' Y) ≤ C1 * nM v x' * nM v Y := nM_rowMix_le v C1 hmul x' Y
        _ ≤ 1 / 2 * nM v Y := mul_le_mul_of_nonneg_right hsmall hpos.le
        _ < nM v Y := by linarith

  have hΦC : ∀ Y, Φv (rowMix C Y) = Φv Y := by
    intro Y
    by_cases hY : nM v Y ≤ R
    · rw [hC, rowMix_one_add]
      refine hinvU Y _ (hball ?_)
      show nM v (rowMix x' Y) ≤ ρ
      calc nM v (rowMix x' Y) ≤ C1 * nM v x' * nM v Y := nM_rowMix_le v C1 hmul x' Y
        _ ≤ C1 * nM v x' * R := mul_le_mul_of_nonneg_left hY (mul_nonneg hC1 (nM_nonneg _))
        _ ≤ ρ := hsmall2
    · have h1 : Y ∉ tsupport Φv := fun h => hY ((hR0 Y h).trans (le_max_left _ _))
      have h2 : rowMix C Y ∉ tsupport Φv := fun h => hY ((hnorm Y) ▸ ((hR0 _ h).trans (le_max_left _ _)))
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]

  have hCu : IsUnit C.det := by
    have := hdet x hx0
    rw [hCdef, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact this.map _
  let e : (Fin n → Fin M → Fv F v ⊗[F] E) ≃+ (Fin n → Fin M → Fv F v ⊗[F] E) :=
    { toFun := rowMix C
      invFun := rowMix C⁻¹
      left_inv := fun Y => by rw [rowMix_mul, Matrix.nonsing_inv_mul C hCu, rowMix_one]
      right_inv := fun Y => by rw [rowMix_mul, Matrix.mul_nonsing_inv C hCu, rowMix_one]
      map_add' := rowMix_add C }
  have hcont : ∀ P : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), Continuous (rowMix (M := M) P) := by
    intro P
    refine continuous_pi fun c => continuous_pi fun i => continuous_finsetSum _ fun k _ => ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply k))
  have hmp : MeasurePreserving e μv μv := by
    refine PositivityTheory.SiegelWeilFormula.OswLocFin.measurePreserving_of_addEquiv μv e (hcont C) (hcont C⁻¹)
      {Y | nM v Y ≤ 1} (isCompact_ballM 1) ?_ ?_
    · refine ⟨0, ?_⟩
      rw [(isOpen_ballM (v := v) (p := n) (q := M) one_pos).interior_eq]
      show nM v (0 : Fin n → Fin M → Fv F v ⊗[F] E) ≤ 1
      rw [nM_zero]; exact zero_le_one
    · ext Y
      show nM v (rowMix C Y) ≤ 1 ↔ nM v Y ≤ 1
      rw [hnorm]
  have hemb : MeasurableEmbedding e :=
    (Homeomorph.mk e.toEquiv (hcont C) (hcont C⁻¹)).measurableEmbedding
  unfold jtR
  rw [hb']
  have hint : ∀ Y, Φv Y * ψR (trPair (Fv F v) ((C)ᵀ * (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) * (1 + x))
      (gramR (Fv F v) σ J Y)) =
      (fun Z => Φv Z * ψR (trPair (Fv F v) (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (gramR (Fv F v) σ J Z))) (e Y) := by
    intro Y
    show _ = Φv (rowMix C Y) * _
    rw [hΦC, hCdef, trPair_conj (Fv F v) σ hcm J (1 + x) b Y]
    rfl
  simp_rw [hint]
  exact hmp.integral_comp hemb (fun Z => Φv Z * ψR (trPair (Fv F v) (b : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (gramR (Fv F v) σ J Z)))
end PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem jtR_conj_inv (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M n : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (ψR : Fv F v → ℂ) (μv : Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    [μv.IsAddHaarMeasure] (Φv : (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ) (hΦ : IsSB Φv) :
    ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r → ∀ b b' : HermR (Fv F v) σ n,
      (b' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) = ((1 + x).map (sigR (Fv F v) σ))ᵀ * b * (1 + x) →
      jtR (Fv F v) σ J ψR μv Φv b' = jtR (Fv F v) σ J ψR μv Φv b :=
  SwSplit.jtR_conj_inv' v σ hcm J ψR μv Φv hΦ
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open ShNu
theorem lattice_norm_conj_invariant (v : HeightOneSpectrum (𝓞 F)) (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {n : ℕ}
    (lam : Measure (Fin n → Fv F v ⊗[F] E)) [lam.IsAddHaarMeasure] (L₁ L₂ : AddSubgroup (Fin n → Fv F v ⊗[F] E))
    (h₁ : IsCO L₁) (h₂ : IsCO L₂) :
    ∃ r > 0, ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r → ∀ B : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E),
      nu2 lam L₁ L₂ (((1 + x).map (sigR (Fv F v) σ))ᵀ * B * (1 + x)) = nu2 lam L₁ L₂ B := by
  obtain ⟨Cm, hCm0, hCm⟩ := exists_nM_mul v (E := E) n n n
  obtain ⟨Cs, hCs0, hCs⟩ := exists_nM_sig v σ n n
  obtain ⟨rd, hrd, hdet⟩ := exists_isUnit_det v (E := E) n
  obtain ⟨r₁, hr₁, hst₁⟩ := stable v h₁
  obtain ⟨r₂, hr₂, hst₂⟩ := stable v h₂
  set rh : ℝ := 1 / (2 * (Cm + 1)) with hrh
  have hrh0 : 0 < rh := by positivity
  have hrhC : ∀ t, 0 ≤ t → t ≤ rh → Cm * t ≤ 1 / 2 := by
    intro t ht0 ht
    calc Cm * t ≤ (Cm + 1) * rh := mul_le_mul (by linarith) ht ht0 (by linarith)
      _ = 1 / 2 := by rw [hrh]; field_simp
  refine ⟨min (min rd rh) (min r₂ (min r₁ rh / (Cs + 1))), by positivity, fun x hx B => ?_⟩
  have hx0 := nM_nonneg (v := v) x
  have hxd : nM v x ≤ rd := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxh : nM v x ≤ rh := hx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx2 : nM v x ≤ r₂ := hx.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxs : nM v x ≤ min r₁ rh / (Cs + 1) := hx.trans ((min_le_right _ _).trans (min_le_right _ _))

  have hcs : nM v (cs σ x) ≤ min r₁ rh := by
    calc nM v (cs σ x) = nM v (x.map (sigR (Fv F v) σ)) := nM_transpose _
      _ ≤ Cs * nM v x := hCs x
      _ ≤ (Cs + 1) * nM v x := by nlinarith
      _ ≤ min r₁ rh := by
          rw [le_div_iff₀ (by linarith)] at hxs; linarith
  have hcs0 := nM_nonneg (v := v) (cs σ x)
  have hcs1 : nM v (cs σ x) ≤ r₁ := hcs.trans (min_le_left _ _)
  have hcsh : nM v (cs σ x) ≤ rh := hcs.trans (min_le_right _ _)

  set a : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := 1 + x with ha_def
  have ha : IsUnit a.det := hdet x hxd
  have has : IsUnit (cs σ a).det := isUnit_det_cs σ ha
  have has' : IsUnit (1 + cs σ x).det := by rw [← cs_one_add]; exact has
  have hai : nM v ((a⁻¹ - 1 : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) ≤ r₂ :=
    (inv_small hCm (hrhC _ hx0 hxh) ha).trans hx2
  have hasi : nM v (((cs σ a)⁻¹ - 1 : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) ≤ r₁ := by
    rw [ha_def, cs_one_add]; exact (inv_small hCm (hrhC _ hcs0 hcsh) has').trans hcs1
  have hsplit : ∀ P : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), P = 1 + (P - 1) := fun P => by abel
  have hL2a : ∀ y ∈ L₂, a.mulVec y ∈ L₂ := hst₂ x hx2
  have hL2ai : ∀ y ∈ L₂, a⁻¹.mulVec y ∈ L₂ := by rw [hsplit a⁻¹]; exact hst₂ _ hai
  have hL1as : ∀ y ∈ L₁, (cs σ a).mulVec y ∈ L₁ := by rw [ha_def, cs_one_add]; exact hst₁ _ hcs1
  have hL1asi : ∀ y ∈ L₁, (cs σ a)⁻¹.mulVec y ∈ L₁ := by rw [hsplit (cs σ a)⁻¹]; exact hst₁ _ hasi

  have hPQ : (cs σ a)⁻¹ * cs σ a = 1 := Matrix.nonsing_inv_mul _ has
  have hQP : cs σ a * (cs σ a)⁻¹ = 1 := Matrix.mul_nonsing_inv _ has
  set e := mulVecEquiv _ _ hPQ hQP with he
  have hmp : MeasurePreserving e lam lam := by
    refine measurePreserving_of_addEquiv lam e (Continuous.matrix_mulVec continuous_const continuous_id)
      (Continuous.matrix_mulVec continuous_const continuous_id) (L₁ : Set (Fin n → Fv F v ⊗[F] E)) h₁.2
      (by rw [h₁.1.interior_eq]; exact ⟨0, L₁.zero_mem⟩) ?_
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe, he, mulVecEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · intro hy
      have := hL1as _ hy
      rwa [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec] at this
    · exact hL1asi y

  have hset : Sx L₁ L₂ ((a.map (sigR (Fv F v) σ))ᵀ * B * a) = e ⁻¹' Sx L₁ L₂ B := by
    have hcsa : (a.map (sigR (Fv F v) σ))ᵀ = cs σ a := rfl
    rw [hcsa]
    ext z
    simp only [Sx, Set.mem_preimage, Set.mem_setOf_eq, he, mulVecEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨y, hy, y', hy', rfl⟩
      refine ⟨(cs σ a)⁻¹.mulVec y, hL1asi y hy, a.mulVec y', hL2a y' hy', ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ,
        Matrix.one_mul]
    · rintro ⟨y, hy, y', hy', hz⟩
      refine ⟨(cs σ a).mulVec y, hL1as y hy, a⁻¹.mulVec y', hL2ai y' hy', ?_⟩
      have hz' : z = (cs σ a).mulVec ((cs σ a)⁻¹.mulVec z) := by
        rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      rw [hz', hz, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha, Matrix.mul_one]
  have hmeas := hmp.measure_preimage (measurableSet_Sx h₁ h₂ B).nullMeasurableSet
  show (lam (Sx L₁ L₂ ((a.map (sigR (Fv F v) σ))ᵀ * B * a)) / lam L₁).toReal = (lam (Sx L₁ L₂ B) / lam L₁).toReal
  rw [hset, hmeas]
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
namespace Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem shellP_core {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (n : ℕ) (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) μv νv lam L₁ L₂ Φv g T
    (h : Hyp σ M J n ψ v μv νv lam L₁ L₂ Φv g T) (q : ℝ) (hq : 1 < q) : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ z : ℂ,
      ∫ b in {b : HermR (Fv F v) σ n | R < nM v b.1 ∧ nM v b.1 ≤ q * R},
        whI (Fv F v) σ J (psiV F ψ v) μv Φv (nu2 lam L₁ L₂) T.1 z b ∂νv = 0 := by
  haveI : νv.IsAddHaarMeasure := h.sdH.1
  haveI : μv.IsAddHaarMeasure := h.sdW.1
  haveI : lam.IsAddHaarMeasure := h.haar
  obtain ⟨r1, hr1, hpres⟩ := exists_normPres v σ n
  obtain ⟨r2, hr2, hinv⟩ := exists_inv (E := E) v n
  obtain ⟨r3, hr3, hJ⟩ := jtR_conj_inv v σ h.cm J (psiV F ψ v) μv Φv h.sb
  obtain ⟨r4, hr4, hnu⟩ := lattice_norm_conj_invariant v σ h.cm lam L₁ L₂ h.co₁ h.co₂
  obtain ⟨Cq, hCq, hquad⟩ := exists_quad v σ T.1
  obtain ⟨Cν, hCν, hnt⟩ := exists_nontriv v σ h.cm h.chr T.1 h.unit
  obtain ⟨ε, hε, hsmall⟩ := exists_psiV_small (v := v) h.chr
  set r0 := min (min r1 r2) (min r3 r4) with hr0def
  have hr0 : 0 < r0 := lt_min (lt_min hr1 hr2) (lt_min hr3 hr4)
  refine ⟨max (max (Cν / r0) (Cq * Cν ^ 2 * q / ε)) 1, fun R hR z => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hRa : Cν / r0 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hRb : Cq * Cν ^ 2 * q / ε ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  set r := Cν / R with hrdef
  have hrpos : 0 < r := div_pos hCν hRpos
  have hrr0 : r ≤ r0 := by rw [hrdef, div_le_iff₀ hRpos, mul_comm]; rwa [div_le_iff₀ hr0] at hRa
  have hrle : ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r →
      nM v x ≤ r1 ∧ nM v x ≤ r2 ∧ nM v x ≤ r3 ∧ nM v x ≤ r4 := fun x hx =>
    ⟨hx.trans (hrr0.trans ((min_le_left _ _).trans (min_le_left _ _))),
     hx.trans (hrr0.trans ((min_le_left _ _).trans (min_le_right _ _))),
     hx.trans (hrr0.trans ((min_le_right _ _).trans (min_le_left _ _))),
     hx.trans (hrr0.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

  let x' : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) → Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) := fun x =>
    if hx : nM v x ≤ r then Classical.choose (hinv x (hrle x hx).2.1) else -x
  have hx'1 : ∀ x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E), nM v x ≤ r →
      (1 + x) * (1 + x' x) = 1 ∧ (1 + x' x) * (1 + x) = 1 := by
    intro x hx
    have hs := Classical.choose_spec (hinv x (hrle x hx).2.1)
    simp only [x', dif_pos hx]
    exact ⟨hs.1, hs.2.1⟩
  let φ : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) → HermR (Fv F v) σ n → HermR (Fv F v) σ n := fun x b =>
    if hx : nM v x ≤ r then conjE h.cm (1 + x) (1 + x' x) (hx'1 x hx).1 (hx'1 x hx).2 b else b
  set S := {b : HermR (Fv F v) σ n | R < nM v b.1 ∧ nM v b.1 ≤ q * R} with hSdef
  have hSm : MeasurableSet S := by
    have hc : Measurable fun b : HermR (Fv F v) σ n => nM v b.1 :=
      (show Continuous fun b : HermR (Fv F v) σ n => nM v b.1 from continuous_nM.comp continuous_subtype_val).measurable
    exact (measurableSet_lt measurable_const hc).inter (measurableSet_le hc measurable_const)
  let U := ballSub (v := v) (E := E) n r hrpos.le
  have hUm : MeasurableSet (U : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) :=
    (isClosed_le continuous_nM continuous_const).measurableSet
  obtain ⟨m, hm⟩ : ∃ m : Measure (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)), m.IsAddHaarMeasure :=
    ⟨Measure.addHaar, inferInstance⟩
  have hUo : IsOpen (U : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) := isOpen_ballM hrpos
  have hU0 : m U ≠ 0 := hUo.measure_ne_zero m ⟨0, (le_of_eq nM_zero).trans hrpos.le⟩
  haveI := hm
  have hUf : m U ≠ ⊤ := (show IsCompact (U : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) from
    isCompact_ballM r).measure_lt_top.ne
  refine avg_zero νv m (U : Set (Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) S
    (whI (Fv F v) σ J (psiV F ψ v) μv Φv (nu2 lam L₁ L₂) T.1 z) (fun b x => chi ψ T b x) φ hU0 hUf ?_ ?_ ?_ ?_
    (continuous_chi h.chr T) hSm hUm
  ·
    intro x hx
    have hx0 : nM v x ≤ r := hx
    have e1 : ∀ b, φ x b = conjE h.cm (1 + x) (1 + x' x) (hx'1 x hx0).1 (hx'1 x hx0).2 b := fun b => by
      simp only [φ, dif_pos hx0]
    simp only [e1]
    exact setIntegral_conj h.cm νv x (x' x) (hx'1 x hx0).1 (hx'1 x hx0).2 (fun b => hpres x (hrle x hx0).1 b)
      (fun t => R < t ∧ t ≤ q * R) hSm _
  ·
    intro x hx b hb
    have hx0 : nM v x ≤ r := hx
    have e1 : φ x b = conjE h.cm (1 + x) (1 + x' x) (hx'1 x hx0).1 (hx'1 x hx0).2 b := by
      simp only [φ, dif_pos hx0]
    rw [e1]
    have hval : (conjE h.cm (1 + x) (1 + x' x) (hx'1 x hx0).1 (hx'1 x hx0).2 b).1 = conjM σ (1 + x) b.1 := rfl
    have hnu' : nu2 lam L₁ L₂ (conjM σ (1 + x) b.1) = nu2 lam L₁ L₂ b.1 :=
      hnu x (hrle x hx0).2.2.2 b.1
    have hJ' : jtR (Fv F v) σ J (psiV F ψ v) μv Φv (conjE h.cm (1 + x) (1 + x' x) (hx'1 x hx0).1 (hx'1 x hx0).2 b) =
        jtR (Fv F v) σ J (psiV F ψ v) μv Φv b := hJ x (hrle x hx0).2.2.1 b _ hval
    have hq1 : psiV F ψ v (-trPair (Fv F v) T.1 (cs σ x * b.1 * x)) = 1 := by
      apply hsmall
      rw [norm_neg]
      refine (hquad x b.1).trans ?_
      have hb2 : nM v b.1 ≤ q * R := hb.2
      have hxr : nM v x ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (nM_nonneg x) hx0 2
      calc Cq * nM v x ^ 2 * nM v b.1 ≤ Cq * r ^ 2 * (q * R) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hxr hCq) hb2 (nM_nonneg _)
            exact mul_nonneg hCq (sq_nonneg r)
        _ = Cq * Cν ^ 2 * q / R := by rw [hrdef]; field_simp
        _ ≤ ε := by rw [div_le_iff₀ hRpos, mul_comm ε R]; rwa [div_le_iff₀ hε] at hRb
    simp only [whI, hnu', hJ', hval, trPair_conj h.cm, chi]
    rw [neg_add, neg_add, psiV_add, psiV_add, hq1]
    ring
  ·
    intro b hb
    have hbpos : 0 < nM v b.1 := lt_trans hRpos hb.1
    have hC : Cν ≤ r * nM v b.1 := by
      rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hRpos]
      exact mul_le_mul_of_nonneg_left hb.1.le hCν.le
    obtain ⟨x₀, hx₀, hne⟩ := hnt b.1 hbpos r hC
    exact setIntegral_char_eq_zero m U hUm (chi ψ T b) (chi_add ψ T b) (x₀ := x₀) hx₀ hne
  · intro b x
    exact (norm_psiV h.chr _).le
end Shell
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
theorem shellP : ShellP := fun F E _ _ _ _ _ σ M J n ψ v μv νv lam L₁ L₂ Φv g T h q hq =>
  Shell.shellP_core σ M J n ψ v μv νv lam L₁ L₂ Φv g T h q hq
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
end
section
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem locFinX : PositivityTheory.SiegelWeilFormula.Gen.LocFinX := locFinX_of shellP convP dualP
end PositivityTheory.SiegelWeilFormula.SwLocFin
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
theorem solution : PositivityTheory.SiegelWeilFormula.Gen.LocFin2 := by
  exact locFin2_of_X locFinX

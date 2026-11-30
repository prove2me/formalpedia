-- Prove2me | solution 1 for GlobalTheory.InertContent.orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:08:34.284128+00:00
-- url     : https://prove2.me/submissions/ec5372df-27be-48df-8f47-e74e90b63a50

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
import Theorems.hex_24.hex_be.Thm_GlobalTheory_InertContent_one_le_log
import Theorems.hex_fc.hex_66.Thm_GlobalTheory_InertContent_add_le
import Theorems.hex_59.hex_5f.Thm_GlobalTheory_InertContent_inv_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_f2.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_bound
import Theorems.hex_66.hex_bd.Thm_Formalism_LatticeIndexTer_one_le_log
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_c2.hex_f0.Thm_GlobalTheory_T_exists_goodIntegerPlan_low_levels_bound
import Theorems.hex_fc.hex_d2.Thm_GlobalTheory_T_flow_programme_bounds_and_low_level_optimum
import Theorems.hex_3f.hex_7d.Thm_GlobalTheory_T_levelsUsed_balancedValue_orbitSums
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent
set_option maxHeartbeats 800000
namespace GlobalTheory.InertContent
theorem _root_.solution (l d : ℕ) [NeZero d] (hl : 5 ≤ l) (m k : ℕ) (hmk : m + 3 ≤ k) (hm : 1 ≤ m) (W : ZMod d → ℕ) (w : ZMod d → ℝ)
    (T θ E : ℝ) (hT : 1 ≤ T) (hw : ∀ a, 0 < w a) (hlo : ∀ a, (1 - θ) * w a ≤ T * W a) (hhi : ∀ a, T * W a ≤ w a + E)
    (hE : 0 ≤ E) (hθ : 0 ≤ θ ∧ θ ≤ 1) (hθm : ((k : ℝ) - 1) * θ ≤ 5 * m) (Good : ZMod d → ℕ → Set ℕ)
    (hG : ∀ a, ∀ i ∈ oddLevels d, i < i0 k l → Windows (S0 l (i0 k l) (k - 1)) (Good a i)) :
    ∃ p : Plan l d W, (∀ a i, i0 k l ≤ i → p.y a i = 0) ∧ (∀ a i, p.y a i ≠ 0 → p.y a i ∈ Good a i) ∧
      T * p.bound (k - 1) m ≤ Fnum l d (fun a => ((k : ℝ) - 1) * w a) +
        (32 * Real.log k * m / l + k * thl k l) * (∑ a, w a) +
        d * (4 * k * E / l + 3535 * T * ((k : ℝ) - 1) ^ 3 * Real.log k ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hk' : (m : ℝ) + 3 ≤ k := by exact_mod_cast hmk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hL : 1 ≤ Real.log k := one_le_log (by linarith)
  have hi : (i0 k l : ℝ) ≤ 5 * Real.log k := by
    have := GlobalTheory.T.levelsUsed_balancedValue_orbitSums.2.1 k l (by omega) hl
    linarith
  have hth : 0 ≤ thl k l := by
    rw [(GlobalTheory.T.levelsUsed_balancedValue_orbitSums.1 k l (by omega) (by omega)).2.2.2]; positivity
  have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  obtain ⟨p, h1, h2, h3⟩ := GlobalTheory.T.exists_goodIntegerPlan_low_levels_bound l d hl (k - 1) m k (S0 l (i0 k l) (k - 1)) (by omega) (by omega) W
    (fun a => (1 - θ) * w a / T) Good
    (fun a => ⟨div_nonneg (mul_nonneg hθ1 (hw a).le) hT0.le, by
      rw [div_le_iff₀ hT0]; linarith [hlo a]⟩) hG
  refine ⟨p, h1, h2, ?_⟩
  have hadd := add_le l k (i0 k l) hl (by omega) hi
  obtain ⟨g1, g2, g3, g4⟩ := inv_le hl
  have hD : ∀ a, 0 ≤ ((k : ℝ) - 1) * w a := fun a => mul_nonneg (by linarith) (hw a).le
  obtain ⟨f1, f2, -⟩ := GlobalTheory.T.flow_programme_bounds_and_low_level_optimum l d (fun a => ((k : ℝ) - 1) * w a) (by omega) hD
  have hF0 : 0 ≤ Fnum l d (fun a => ((k : ℝ) - 1) * w a) :=
    le_trans (mul_nonneg g4 (Finset.sum_nonneg fun a _ => hD a)) f1
  have hF : Fnum l d (fun a => ((k - 1 : ℕ) : ℝ) * ((1 - θ) * w a / T)) =
      (1 - θ) / T * Fnum l d (fun a => ((k : ℝ) - 1) * w a) := by
    rw [← f2 _ (div_nonneg hθ1 hT0.le), hn]
    congr 1; funext a; ring
  have hA : ∑ a, (1 - θ) * w a / T = (1 - θ) * (∑ a, w a) / T := by
    rw [Finset.mul_sum, Finset.sum_div]
  have hB : T * ∑ a, (W a : ℝ) ≤ (∑ a, w a) + d * E := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => hhi a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]; simp [ZMod.card]
  have hA0 : 0 ≤ ∑ a, w a := Finset.sum_nonneg fun a _ => (hw a).le
  rw [hF, Finset.sum_sub_distrib, hA] at h3
  generalize (S0 l (i0 k l) (k - 1) : ℝ) + Real.logb l ((k - 1 : ℕ) : ℝ) + 1 = Q at h3 hadd
  rw [hn] at h3
  generalize Fnum l d (fun a => ((k : ℝ) - 1) * w a) = F at *
  generalize ∑ a, w a = A at *
  generalize ∑ a, (W a : ℝ) = B at *
  generalize Real.log k = L at *
  generalize thl k l = t at *
  generalize gam l = γ at *
  have hI : (0 : ℝ) ≤ i0 k l := Nat.cast_nonneg _
  generalize (i0 k l : ℝ) = I at h3 hi hI
  have h5 : (5 : ℝ) ≤ l := by exact_mod_cast hl
  have hu : 0 ≤ ((l : ℝ) - 1)⁻¹ := inv_nonneg.2 (by linarith)
  have hv : 0 ≤ (l : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 hT0.le
  have e : T * ((1 - θ) / T * F + t * ((k : ℝ) - 1) * ((1 - θ) * A / T) +
      ((k : ℝ) - 1) * γ * (B - (1 - θ) * A / T) + m * B / ((l : ℝ) - 1) +
      2 * I * m * ((1 - θ) * A / T) / ((l : ℝ) - 1) + d * I * (((k : ℝ) - 1) * Q)) =
      (1 - θ) * F + t * ((k : ℝ) - 1) * ((1 - θ) * A) + ((k : ℝ) - 1) * γ * (T * B - (1 - θ) * A) +
      m * (T * B) * ((l : ℝ) - 1)⁻¹ + 2 * I * m * ((1 - θ) * A) * ((l : ℝ) - 1)⁻¹ + d * (T * I * (((k : ℝ) - 1) * Q)) := by
    generalize ((l : ℝ) - 1) = x
    field_simp
  rw [e] at h4
  refine h4.trans ?_
  simp only [div_eq_mul_inv]
  generalize ((l : ℝ) - 1)⁻¹ = u at *
  generalize (l : ℝ)⁻¹ = v at *
  have hN : 0 ≤ (k : ℝ) - 1 := by linarith
  have hθA : (1 - θ) * A ≤ A := mul_le_of_le_one_left hA0 (by linarith only [hθ.1])
  have hθA0 : 0 ≤ (1 - θ) * A := mul_nonneg hθ1 hA0
  have hdE : 0 ≤ d * E := mul_nonneg hd hE
  have hmA : 0 ≤ m * A * v := by positivity
  have t1 : (1 - θ) * F ≤ F := mul_le_of_le_one_left hF0 (by linarith only [hθ.1])
  have t2 : t * ((k : ℝ) - 1) * ((1 - θ) * A) ≤ k * t * A := by
    calc t * ((k : ℝ) - 1) * ((1 - θ) * A) ≤ t * k * A := by gcongr; linarith
      _ = _ := by ring
  have t3 : ((k : ℝ) - 1) * γ * (T * B - (1 - θ) * A) ≤ 10 * (m * A * v) + 2 * (k * (d * E) * v) := by
    calc ((k : ℝ) - 1) * γ * (T * B - (1 - θ) * A) ≤ ((k : ℝ) - 1) * γ * (θ * A + d * E) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ ((k : ℝ) - 1) * (2 * v) * (θ * A + d * E) := by
          have := hθ.1
          gcongr
      _ = 2 * v * ((((k : ℝ) - 1) * θ) * A + ((k : ℝ) - 1) * (d * E)) := by ring
      _ ≤ 2 * v * ((5 * m) * A + k * (d * E)) := by gcongr; linarith
      _ = _ := by ring
  have t4 : m * (T * B) * u ≤ 2 * (m * A * v) + 2 * (k * (d * E) * v) := by
    calc m * (T * B) * u ≤ m * (A + d * E) * (2 * v) := by gcongr
      _ = 2 * (m * A * v) + 2 * (m * (d * E) * v) := by ring
      _ ≤ _ := by gcongr; linarith
  have t5 : 2 * I * m * ((1 - θ) * A) * u ≤ 20 * (L * (m * A * v)) := by
    calc 2 * I * m * ((1 - θ) * A) * u ≤ 2 * (5 * L) * m * A * (2 * v) := by gcongr
      _ = _ := by ring
  have t6 : d * (T * I * (((k : ℝ) - 1) * Q)) ≤ d * (3535 * T * ((k : ℝ) - 1) ^ 3 * L ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hd
    calc T * I * (((k : ℝ) - 1) * Q) ≤ T * I * (((k : ℝ) - 1) * (707 * ((k : ℝ) - 1) ^ 2 * L)) := by gcongr
      _ ≤ T * (5 * L) * (((k : ℝ) - 1) * (707 * ((k : ℝ) - 1) ^ 2 * L)) := by gcongr
      _ = _ := by ring
  have t7 : m * A * v ≤ L * (m * A * v) := le_mul_of_one_le_left hmA hL
  linarith only [t1, t2, t3, t4, t5, t6, t7]
end GlobalTheory.InertContent

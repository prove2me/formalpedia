-- Prove2me | solution 1 for UpperTheory.Lit.exists_prime_modEq_le_rpow_of_primesRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:31.212024+00:00
-- url     : https://prove2.me/submissions/12a60bec-3d82-400d-8f01-26dd30749e2a

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_PrimesInProgressionNonempty
import Definitions.hex_81.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesAPIntervalOfPrimesRel
import Definitions.hex_f2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimesInProgressionsRelativeErrorStatement
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_Linnik
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_50.Thm_GlobalTheory_ZeroGapNearOne_log_pos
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


section
namespace UpperTheory.Lit
private theorem intervalIntegrable_inv_log_theta_correspondence (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  have key : ∀ t ∈ Set.uIcc a b, 2 ≤ t := fun t ht => le_trans (le_inf ha hb) ht.1
  apply ContinuousOn.div continuousOn_const
  · exact Real.continuousOn_log.mono (fun t ht =>
      Set.mem_compl_singleton_iff.mpr (by linarith [key t ht] : (0:ℝ) < t).ne')
  · intro t ht
    exact (Real.log_pos (by linarith [key t ht])).ne'
private theorem li_sub_li_pos_of_lt (Y X : ℝ) (hY : 2 ≤ Y) (h : Y < X) :
    0 < Formalism.HermitianLattices.GL2PrimeSums.Li X - Formalism.HermitianLattices.GL2PrimeSums.Li Y := by
  unfold Formalism.HermitianLattices.GL2PrimeSums.Li
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log_theta_correspondence 2 X le_rfl (by linarith))
    (intervalIntegrable_inv_log_theta_correspondence 2 Y le_rfl hY)]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_inv_log_theta_correspondence Y X hY (by linarith))
  · intro t ht
    exact one_div_pos.mpr (Real.log_pos (by linarith [ht.1]))
  · exact h
private theorem li_nonneg_of_two_le (X : ℝ) (hX : 2 ≤ X) : 0 ≤ Formalism.HermitianLattices.GL2PrimeSums.Li X := by
  unfold Formalism.HermitianLattices.GL2PrimeSums.Li
  exact intervalIntegral.integral_nonneg hX
    (fun t ht => one_div_nonneg.mpr (Real.log_nonneg (by linarith [ht.1])))
private theorem li_pos_of_two_lt (X : ℝ) (hX : 2 < X) : 0 < Formalism.HermitianLattices.GL2PrimeSums.Li X := by
  have h := li_sub_li_pos_of_lt 2 X le_rfl hX
  have h2 : Formalism.HermitianLattices.GL2PrimeSums.Li 2 = 0 := by
    unfold Formalism.HermitianLattices.GL2PrimeSums.Li
    exact intervalIntegral.integral_same
  linarith
end UpperTheory.Lit
end

set_option autoImplicit false
open UpperTheory UpperTheory.Lit
namespace UpperTheory.Lit
theorem _root_.solution : GlobalTheory.Lin.PrimesRel → ∃ A : ℝ, 1 ≤ A ∧ ∀ a M : ℕ, 2 < M → a.Coprime M →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD M] ∧ (p : ℝ) ≤ (M : ℝ) ^ A := by
  rintro ⟨c₁, c₂, c₃, CA, cS, hc₁, hc₁', hc₂, hc₃, hCA, hcS, H⟩
  set L : ℝ := |Real.log (4 * CA)| + 1 with hL
  have hL1 : 1 ≤ L := by
    have := abs_nonneg (Real.log (4 * CA))
    linarith
  obtain ⟨A, hA1, hAc₂, hAL⟩ : ∃ A : ℝ, 1 ≤ A ∧ c₂ ≤ A ∧ L ^ 2 ≤ c₃ * A := by
    refine ⟨max (max 1 c₂) (L ^ 2 / c₃), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
    have : L ^ 2 / c₃ ≤ max (max 1 c₂) (L ^ 2 / c₃) := le_max_right _ _
    rwa [div_le_iff₀ hc₃, mul_comm] at this
  refine ⟨A, hA1, ?_⟩
  intro a M hM hcop
  haveI : NeZero M := ⟨by omega⟩
  obtain ⟨-, -, H3⟩ := H M (by omega)
  have hM3 : (3:ℝ) ≤ M := by exact_mod_cast (show 3 ≤ M by omega)
  have hMpos : (0:ℝ) < M := by linarith
  have hlogM : 1 ≤ Real.log M := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set X : ℝ := (M : ℝ) ^ A with hXdef
  have hlogX : Real.log X = A * Real.log M := by
    rw [hXdef]
    exact Real.log_rpow hMpos A
  have hX3 : 3 ≤ X := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ M) hA1
    rw [Real.rpow_one] at this
    linarith
  have hXc₂ : (M : ℝ) ^ c₂ ≤ X := Real.rpow_le_rpow_of_exponent_le (by linarith) hAc₂
  have herr : CA * (Real.exp (-c₃ * Real.log X / Real.log M) +
      Real.exp (-√(c₃ * Real.log X))) < 1 := by
    rw [hlogX]
    have hlM : Real.log (M : ℝ) ≠ 0 := (by linarith : (0:ℝ) < Real.log M).ne'
    have e1 : -c₃ * (A * Real.log M) / Real.log M = -(c₃ * A) := by
      field_simp
    rw [e1]
    have hLL : L ≤ L ^ 2 := by nlinarith
    have i1 : Real.exp (-(c₃ * A)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
    have i2 : Real.exp (-√(c₃ * (A * Real.log M))) ≤ Real.exp (-L) := by
      apply Real.exp_le_exp.mpr
      have s1 : √(L ^ 2) ≤ √(c₃ * (A * Real.log M)) := Real.sqrt_le_sqrt (by
        nlinarith [mul_nonneg (mul_nonneg hc₃.le (by linarith : (0:ℝ) ≤ A))
          (by linarith : (0:ℝ) ≤ Real.log M - 1)])
      rw [Real.sqrt_sq (by linarith)] at s1
      linarith
    have hE : Real.exp (-L) * (4 * CA) < 1 := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 4 * CA), ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [le_abs_self (Real.log (4 * CA))])
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add i1 i2) hCA.le]
  have key : ∃ (θ : ℤ) (β : ℝ), GlobalTheory.Lin.ExcData c₁ M a θ β ∧
      0 < Formalism.HermitianLattices.GL2PrimeSums.Emain θ β X := by
    by_cases hex : ∃ (χ : DirichletCharacter ℂ M) (β : ℝ), GlobalTheory.Lin.IsExc c₁ χ β
    · obtain ⟨χ, β, hχ⟩ := hex
      have hunit : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr hcop
      have h2 : χ (a : ZMod M) ^ 2 = 1 := by
        rw [← MulChar.pow_apply' χ (by norm_num : (2:ℕ) ≠ 0), hχ.1, MulChar.one_apply hunit]
      have hlpos : 0 < Real.log M := by linarith
      have hβlog : Real.log M - c₁ < β * Real.log M := by
        have := mul_lt_mul_of_pos_right hχ.2.1 hlpos
        rwa [sub_mul, one_mul, div_mul_cancel₀ _ hlpos.ne'] at this
      have hXβ : 2 ≤ X ^ β := by
        rw [Real.rpow_def_of_pos (by linarith), hlogX]
        have hpos : 0 < β * Real.log M := by linarith
        have : Real.log 2 ≤ A * Real.log M * β := by
          have h7 : Real.log 2 < 7 / 8 := by linarith [Real.log_two_lt_d9]
          nlinarith [mul_nonneg (sub_nonneg.mpr hA1) hpos.le]
        calc (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ _ := Real.exp_le_exp.mpr this
      have hXβX : X ^ β < X := by
        have := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < X) hχ.2.2.1
        rwa [Real.rpow_one] at this
      rcases mul_self_eq_one_iff.mp
          (show χ (a : ZMod M) * χ (a : ZMod M) = 1 by rw [← sq]; exact h2) with h | h
      · refine ⟨1, β, Or.inr ⟨χ, hχ, by rw [h]; simp⟩, ?_⟩
        unfold Formalism.HermitianLattices.GL2PrimeSums.Emain
        have := li_sub_li_pos_of_lt _ _ hXβ hXβX
        push_cast
        linarith
      · refine ⟨-1, β, Or.inr ⟨χ, hχ, by rw [h]; simp⟩, ?_⟩
        unfold Formalism.HermitianLattices.GL2PrimeSums.Emain
        have := li_nonneg_of_two_le _ hXβ
        have := li_pos_of_two_lt X (by linarith)
        push_cast
        linarith
    · refine ⟨0, 0, Or.inl ⟨rfl, fun χ β h => hex ⟨χ, β, h⟩⟩, ?_⟩
      unfold Formalism.HermitianLattices.GL2PrimeSums.Emain
      simp only [Int.cast_zero, zero_mul, sub_zero]
      exact li_pos_of_two_lt X (by linarith)
  obtain ⟨θ, β, hexc, hpos⟩ := key
  have hb := H3 a θ β hcop hexc X hXc₂
  have hcard : 0 < ({p ∈ Finset.Icc 1 ⌊X⌋₊ | Nat.Prime p ∧ p ≡ a [MOD M]}).card := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [h0] at hb
    simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg] at hb
    rw [abs_of_pos hpos] at hb
    linarith [mul_lt_of_lt_one_left hpos herr]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨p, hp.2.1, hp.2.2, (Nat.le_floor_iff (by linarith)).mp hp.1.2⟩
end UpperTheory.Lit

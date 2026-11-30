-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.second_psi_bound_of_region_and_zero_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:29:55.694372+00:00
-- url     : https://prove2.me/submissions/4814d639-79cd-4c83-8bb6-d78afa993e61

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_2f.hex_ce.Thm_Formalism_MainNotions_ShortIntervalPrimes_ms_sum
import Theorems.hex_e4.hex_aa.Thm_Formalism_MainNotions_ShortIntervalPrimes_ms_mem
import Theorems.hex_f5.hex_b2.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_free
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_91.hex_5c.Thm_Formalism_HermitianLattices_GL2a2_zero_sum_bound_large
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {Cq c C7 C2 : ℝ} (hc : 0 < c) (hC7 : 0 < C7) (hC2 : 0 < C2) (D : D7) (h6 : adm6 D Cq c)
    (h7 : adm7 D C7) (hZ : ZeroSum C2) : ∃ B c1 : ℝ, 0 < B ∧ 0 < c1 ∧ SecondPsiBound B c1 := by
  obtain ⟨A, a, hA, ha, hH⟩ := Formalism.HermitianLattices.GL2a2.zero_sum_bound_large (min c (1 / 400)) C2
    (lt_min hc (by norm_num)) hC2
  refine ⟨C7 * (3460 + 2 * C2) + A, min a (1 / 2), by positivity, lt_min ha (by norm_num), ?_⟩
  intro Q hQ N _ χ hχ hg u hu
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hN1 : N ≠ 1 := by
    intro h
    subst h
    exact hχ (DirichletCharacter.level_one χ)
  have hN2 : N ≠ 2 := by
    intro h
    subst h
    apply hχ
    apply MulChar.ext
    intro b
    rw [Subsingleton.elim b 1]
    simp
  have hN3 : 3 ≤ N := by
    have := NeZero.ne N
    omega
  have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNQ : (N : ℝ) ≤ Q := hg.2.2.1
  have hQ3 : 3 ≤ Q := hN3'.trans hNQ
  have hN0 : (0 : ℝ) < N := by linarith
  have hlQ1 : 1 < Real.log Q := by
    rw [Real.lt_log_iff_exp_lt hQ]
    have := Real.exp_one_lt_d9
    linarith
  obtain ⟨lu, hlu⟩ : ∃ lu, lu = Real.log u := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt lu := ⟨_, rfl⟩
  rw [← hlu, ← hs]
  have hu' : Real.log Q ^ 2 ≤ lu := by rw [hlu, Real.le_log_iff_exp_le hu0]; exact hu
  have hlu1 : 1 ≤ lu := by nlinarith
  have hs2 : s ^ 2 = lu := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [hs]; exact (Real.le_sqrt' one_pos).2 (by simpa using hlu1)
  have hlQs : Real.log Q ≤ s := by rw [hs]; exact (Real.le_sqrt' (by linarith)).2 hu'
  have hslu : s ≤ lu := by nlinarith
  have hT2 : 2 ≤ Real.exp s := by have := Real.add_one_le_exp s; linarith
  have hTu : Real.exp s ≤ u := by rw [← Real.le_log_iff_exp_le hu0, ← hlu]; exact hslu
  obtain ⟨hfin, hexp⟩ := h7 N χ hg.1 u (Real.exp s) hT2 hTu
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (s / 2) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  have hTX : Real.exp s = X * X := by rw [hX, ← Real.exp_add]; congr 1; ring
  have hXinv : X⁻¹ = Real.exp (-(s / 2)) := by rw [hX, Real.exp_neg]
  have p4 : s ^ 4 ≤ 384 * X := by
    have h := Real.pow_div_factorial_le_exp (s / 2) (by linarith) 4
    have hfac : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac, ← hX] at h
    have e : (s / 2) ^ 4 / 24 = s ^ 4 / 384 := by ring
    rw [e] at h
    linarith
  have w : lu / 2 ≤ u * X⁻¹ := by
    have e : u * X⁻¹ = Real.exp (lu - s / 2) := by
      rw [Real.exp_sub, hlu, Real.exp_log hu0, ← hX, div_eq_mul_inv]
    rw [e]
    calc lu / 2 ≤ lu / 2 + 1 := by linarith
      _ ≤ Real.exp (lu / 2) := Real.add_one_le_exp _
      _ ≤ Real.exp (lu - s / 2) := Real.exp_le_exp.2 (by linarith)

  have tableLogDegreeOne : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have lNQ : Real.log N ≤ Real.log Q := Real.log_le_log hN0 hNQ
  have l1 : Real.log (N * u) = Real.log N + lu := by rw [Real.log_mul hN0.ne' hu0.ne', hlu]
  have l2 : Real.log (N * u * Real.exp s) = Real.log N + lu + s := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', l1, Real.log_exp]
  have q1 : Real.log (N * u * Real.exp s) ^ 2 ≤ 9 * (384 * X) := by
    have h0 : 0 ≤ Real.log (N * u * Real.exp s) := by rw [l2]; linarith
    have h3 : Real.log (N * u * Real.exp s) ≤ 3 * lu := by rw [l2]; linarith
    have h4 := pow_le_pow_left₀ h0 h3 2
    have h5 : (3 * lu) ^ 2 = 9 * s ^ 4 := by rw [← hs2]; ring
    rw [h5] at h4
    linarith
  have e1 : u * Real.log (N * u * Real.exp s) ^ 2 / Real.exp s ≤ 3456 * (u * X⁻¹) := by
    rw [hTX]
    calc u * Real.log (N * u * (X * X)) ^ 2 / (X * X) ≤ u * (9 * (384 * X)) / (X * X) := by
          rw [← hTX]
          gcongr
      _ = 3456 * (u * X⁻¹) := by field_simp; ring
  have e2 : Real.log (N * u) ≤ 4 * (u * X⁻¹) := by rw [l1]; linarith
  have e3 : ∑ᶠ ρ ∈ ZerosBelow χ 1, (zOrd χ ρ : ℝ) / ‖ρ‖ ≤ 2 * C2 * (u * X⁻¹) := by
    refine (hZ Q N χ hχ hg 1 le_rfl).trans ?_
    rw [mul_one]
    calc C2 * Real.log Q ^ 2 ≤ C2 * (2 * (u * X⁻¹)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC2.le
      _ = 2 * C2 * (u * X⁻¹) := by ring

  have hHH := hH Q u (∑ ρ ∈ hfin.toFinset, Multiset.replicate (zOrd χ ρ) ρ) hQ3 hu
  rw [← hlu, ← hs, ms_sum, ms_sum] at hHH
  have e4 : ‖∑ᶠ ρ ∈ ZerosBelow χ (Real.exp s), (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ ≤
      A * u * Real.exp (-a * s) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have h := hHH ?_ ?_
    · simpa [nsmul_eq_mul] using h
    · intro ρ hρ
      obtain ⟨r0, r1, r2, r3⟩ : ρ ∈ ZerosBelow χ (Real.exp s) :=
        hfin.mem_toFinset.mp (ms_mem _ _ hρ)
      exact ⟨r2.le, zero_free hc D h6 hQ3 hg r3⟩
    · have h := hZ Q N χ hχ hg (Real.exp s) (by linarith)
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
      simpa [nsmul_eq_mul, div_eq_mul_inv] using h
  obtain ⟨Em, hEm⟩ : ∃ Em, Em = Real.exp (-min a (1 / 2) * s) := ⟨_, rfl⟩
  rw [← hEm]
  have hEm0 : 0 < Em := by rw [hEm]; exact Real.exp_pos _
  have m1 : X⁻¹ ≤ Em := by
    rw [hXinv, hEm]
    apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_right (min_le_right a (1 / 2)) (by linarith : (0 : ℝ) ≤ s)
    linarith
  have m2 : Real.exp (-a * s) ≤ Em := by
    rw [hEm]
    apply Real.exp_le_exp.2
    have h := mul_le_mul_of_nonneg_right (min_le_left a (1 / 2)) (by linarith : (0 : ℝ) ≤ s)
    linarith
  have m3 : u * X⁻¹ ≤ u * Em := mul_le_mul_of_nonneg_left m1 hu0.le
  calc ‖psi0 χ u‖
      = ‖(psi0 χ u + ∑ᶠ ρ ∈ ZerosBelow χ (Real.exp s), (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)) -
          ∑ᶠ ρ ∈ ZerosBelow χ (Real.exp s), (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖psi0 χ u + ∑ᶠ ρ ∈ ZerosBelow χ (Real.exp s), (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ +
          ‖∑ᶠ ρ ∈ ZerosBelow χ (Real.exp s), (zOrd χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)‖ := norm_sub_le _ _
    _ ≤ C7 * (3456 * (u * X⁻¹) + 4 * (u * X⁻¹) + 2 * C2 * (u * X⁻¹)) + A * u * Real.exp (-a * s) := by
        refine add_le_add (hexp.trans ?_) e4
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) hC7.le
    _ = C7 * (3460 + 2 * C2) * (u * X⁻¹) + A * u * Real.exp (-a * s) := by ring
    _ ≤ C7 * (3460 + 2 * C2) * (u * Em) + A * u * Em :=
        add_le_add (mul_le_mul_of_nonneg_left m3 (by positivity))
          (mul_le_mul_of_nonneg_left m2 (by positivity))
    _ = (C7 * (3460 + 2 * C2) + A) * u * Em := by ring
end Formalism.MainNotions.ShortIntervalPrimes

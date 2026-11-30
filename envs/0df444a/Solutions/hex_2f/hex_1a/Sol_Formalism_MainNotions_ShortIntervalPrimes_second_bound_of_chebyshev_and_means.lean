-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.second_bound_of_chebyshev_and_means
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:50:16.038284+00:00
-- url     : https://prove2.me/submissions/0a7c6bb7-2da9-4ad8-ae89-c3d469e3a8b9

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
import Theorems.hex_ad.hex_8a.Thm_Formalism_MainNotions_ShortIntervalPrimes_kronSym_eq_jacobi
import Theorems.hex_c5.hex_37.Thm_Formalism_MainNotions_ShortIntervalPrimes_zz_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dc.hex_ab.Thm_Formalism_HermitianLattices_GL2PrimeSums_central_sum_estimate
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (eps C' c' : ℝ) (h0 : 0 < eps) (h1 : eps < 1) (hC' : 0 < C') (hc' : 0 < c')
    (D0 : Formalism.BasicNotions.D7) (c1 : ℝ) (hch : adm1 D0 c1) :
    ∃ C x0 : ℝ, 0 < C ∧ 1 < x0 ∧ ∀ x : ℝ, x0 ≤ x → MuBound x eps C' c' → Conclusion4b x eps C := by
  have cheb : ∀ y : ℝ, 0 ≤ y → ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n ≤ 2 * y := by
    intro y hy
    by_cases h : 1 ≤ y
    · exact hch.2 y h
    · push Not at h
      rw [Nat.floor_eq_zero.2 h]; simpa using hy
  obtain ⟨x₀, C, core⟩ := Formalism.HermitianLattices.GL2PrimeSums.central_sum_estimate cheb eps h0 h1 C' c' hC' hc'
  have hev : ∀ᶠ x : ℝ in atTop, 800 * Real.log x ≤ x ^ (eps / 6) := by
    have := (isLittleO_log_rpow_atTop (show 0 < eps / 6 by positivity)).bound (show (0 : ℝ) < 1 / 800 by norm_num)
    filter_upwards [this, eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith
  obtain ⟨x1, hx1⟩ := eventually_atTop.1 hev
  refine ⟨max C 1, max (max x₀ x1) 2, by positivity, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro x hx hmu m0 g1 g2 g3 a0 g4 g5 X g6 g7 g8 ka g9 g10 g11
  have a0' : x₀ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have a1' : x1 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have a2' : 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hCx : C * x * Real.log x ≤ max C 1 * x * Real.log x := by
    have := le_max_left C 1
    gcongr
  by_cases hne : (PPset m0 a0 X).Nonempty
  · obtain ⟨nStar, hst⟩ := hmu m0 g1 g2 g3 a0 g4 g5 X g6 g7 g8
    have hmem : ∀ q ∈ PPset m0 a0 X, q.Prime ∧ q % 4 = 3 ∧ x ^ (400 : ℝ) < q := by
      intro q hq
      unfold PPset at hq
      rw [Finset.mem_filter] at hq
      obtain ⟨-, hp, hcong, hsq⟩ := hq
      refine ⟨hp, ?_, ?_⟩
      · have h4 : (q : ℤ) ≡ a0 [ZMOD 4] := hcong.of_dvd (by
          have : (8 : ℤ) ∣ (m0 : ℤ) := by exact_mod_cast g2
          exact (show (4 : ℤ) ∣ 8 by norm_num).trans this)
        have h4' : (q : ℤ) % 4 = 3 := by rw [← g5]; exact h4
        omega
      · refine lt_of_le_of_lt ?_ hsq
        apply Real.le_sqrt_of_sq_le
        rw [← Real.log_le_log_iff (by positivity) g6, Real.log_pow, Real.log_rpow hx0]
        have := hx1 x a1'
        push_cast
        linarith
    have key := core x a0' m0 (PPset m0 a0 X) ka nStar g2 g1 (by simpa only [zz_eq] using g3) hne hmem g10 g11 g9
      (by simpa only [zz_eq] using hst)
    refine le_trans (le_of_eq ?_) (key.trans hCx)
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    congr 2
    unfold Formalism.HermitianLattices.GL2PrimeSums.sqSum
    rw [zz_eq]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : n ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1; omega
    unfold kron
    rw [kronSym_eq_jacobi q n (hmem q hq).2.1 hn0]
    rfl
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.sum_empty, zero_div]
    positivity
end Formalism.MainNotions.ShortIntervalPrimes

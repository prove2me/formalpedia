-- Prove2me | solution 2 for RootFieldNumerics.factorial_half_power_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:50:23.357033+00:00
-- url     : https://prove2.me/submissions/970fc58d-7064-426d-bec3-5d3ac4e58578

import Definitions.hex_77.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PrimeWeightEqZeroOfLt
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PRestInnerTsumBound
import Definitions.hex_af.hex_04.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LieTermFlagBoundStatement
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormulaStatement
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_83.hex_86.Def_Development_WeilBound_CoreStatements_FlagImmersions_TwoMulThreePowLeFactorial
import Theorems.hex_e8.hex_e7.Thm_RootFieldNumerics_two_mul_three_pow_le_factorial
import Theorems.hex_65.hex_15.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_primeWeight_nonneg_6255b916e79a
import Theorems.hex_7c.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_prime_partial_le_66a4bd05bbf2
import Theorems.hex_6e.hex_13.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestInnerTsumBound_proof_ac904daf09ed
import Theorems.hex_78.hex_80.Thm_RootFieldNumerics_M5_Maj_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
open GroundTheory.Heights₂.Heights.RestTerms (RestInnerTsumBound.proof)
open GroundTheory.Heights₂.Heights.RestTerms.Elem (primeWeight primeWeight_nonneg prime_partial_le)
namespace RootFieldNumerics
theorem _root_.solution (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), (if 2 ≤ k then (1 / 2 : ℝ) ^ (k - 1) / (k.factorial : ℝ) else 0) ≤
      0.3 - 0.3 * (1 / 6 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), if_pos (by omega)]
    have h1 : (1 / 2 : ℝ) ^ (n + 1 + 1 - 1) / ((n + 1 + 1).factorial : ℝ) ≤ 1 / 4 * (1 / 6) ^ n := by
      have h := two_mul_three_pow_le_factorial n
      have h3 : (0 : ℝ) < 2 * 3 ^ n := by positivity
      calc (1 / 2 : ℝ) ^ (n + 1 + 1 - 1) / ((n + 1 + 1).factorial : ℝ)
          ≤ (1 / 2 : ℝ) ^ (n + 1) / (2 * 3 ^ n) :=
            div_le_div_of_nonneg_left (by positivity) h3 h
        _ = 1 / 4 * (1 / 6) ^ n := by
            rw [show (1 / 6 : ℝ) = 1 / 2 * (1 / 3) by norm_num, mul_pow, pow_succ, one_div_pow (3 : ℝ)]
            field_simp
            norm_num
    rw [pow_succ (1 / 6 : ℝ)]
    linarith
end RootFieldNumerics

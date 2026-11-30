-- Prove2me | solution 1 for RootFieldNumerics.rest_sum_total_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:01:03.780452+00:00
-- url     : https://prove2.me/submissions/44d0df0a-323d-46a8-99af-623bf8ed788a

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
import Theorems.hex_20.hex_66.Thm_RootFieldNumerics_factorial_half_power_sum_le
import Theorems.hex_b1.hex_5f.Thm_RootFieldNumerics_rest_sum_primes_bound
import Theorems.hex_0a.hex_8f.Thm_GlobalTheory_T_flag_degree_weight_formula
import Theorems.hex_40.hex_a1.Thm_GlobalTheory_T_lie_term_flag_bound
import Theorems.hex_65.hex_15.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_primeWeight_nonneg_6255b916e79a
import Theorems.hex_7c.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_prime_partial_le_66a4bd05bbf2
import Theorems.hex_6e.hex_13.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestInnerTsumBound_proof_ac904daf09ed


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
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (bad : Finset ℕ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (u : Wt Ψ N) (g : ℝ) (B : ℕ) (Q : Ψ → ℕ → RP Ψ N), 1 ≤ j → j < N → WeightHyp j u g → bigB0 u g < B + 1 → IsDecomp (linRoot u ^ (dimFl Ψ N + 1)) Q → |∑ τ, ∑ k ∈ Finset.Icc 1 N, restSum j bad frob B τ k (Q τ k)| ≤ 2 * (((dimFl Ψ N : ℝ) + 1) * flagDeg u) * ((min j (N - j) : ℕ) * spread u) := by
  intro Ψ _ _ N j bad frob u g B Q hj hjN hW hB hQ
  have hg : 0 < g := hW.1
  have hD : 0 < flagDeg u := (GlobalTheory.T.flag_degree_weight_formula Ψ N u).2.1 hW.2.1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hH : 0 ≤ ‖u‖ / g := by positivity
  set E : ℝ := ((dimFl Ψ N : ℝ) + 1) * flagDeg u with hE
  have hE0 : 0 ≤ E := by positivity
  set j' : ℝ := ((min j (N - j) : ℕ) : ℝ) with hj'
  have hj0 : 0 ≤ j' := Nat.cast_nonneg _
  have key : ∀ τ, |∑ k ∈ Finset.Icc 1 N, restSum j bad frob B τ k (Q τ k)| ≤
      2 * E * (j' * ((⨆ i, u τ i) - ⨅ i, u τ i)) := by
    intro τ
    have hf : (1 : ℝ) ≤ Fintype.card Ψ := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨τ⟩ : 0 < Fintype.card Ψ)
    set U : ℝ := (⨆ i, u τ i) - ⨅ i, u τ i with hU
    have hU0 : 0 ≤ U := by
      have a : Fin N := ⟨0, by omega⟩
      have h1 := le_ciSup (Set.finite_range (u τ)).bddAbove a
      have h2 := ciInf_le (Set.finite_range (u τ)).bddBelow a
      linarith
    set A : ℝ := N * (1 + 2 * (‖u‖ / g)) with hA
    have hA0 : 0 ≤ A := by positivity
    have hb : 0 < bigB0 u g := by unfold bigB0; positivity
    have hAb : 2 * A / bigB0 u g ≤ 1 / 2 := by
      rw [div_le_iff₀ hb, hA]
      unfold bigB0
      set H := ‖u‖ / g
      have h1 : 2 * (N : ℝ) ≤ Fintype.card Ψ * (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hterm : ∀ k ∈ Finset.Icc 1 N, |restSum j bad frob B τ k (Q τ k)| ≤
        5.56 * (E * (j' * U)) * (if 2 ≤ k then (1 / 2 : ℝ) ^ (k - 1) / (k.factorial : ℝ) else 0) := by
      intro k hk
      split_ifs with h2
      · refine (rest_sum_primes_bound j bad frob B τ k (Q τ k) _ _ hb hB h2
          (fun σ => GlobalTheory.T.lie_term_flag_bound Ψ N j u g Q hj hjN hW hQ τ σ k h2 (Finset.mem_Icc.mp hk).2)).trans ?_
        have h3 : (2 * A / bigB0 u g) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) hAb _
        calc E * (j' * (2 ^ (k - 1) / (k.factorial : ℝ)) * U * A ^ (k - 1)) * (5.56 / bigB0 u g ^ (k - 1))
            = 5.56 * (E * (j' * U)) * ((2 * A / bigB0 u g) ^ (k - 1) / (k.factorial : ℝ)) := by
              rw [div_pow, mul_pow 2 A]; ring
          _ ≤ _ := by gcongr
      · simp [restSum, restTerm, h2]
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hs := factorial_half_power_sum_le n
    have h6 : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ n := by positivity
    have hX : 0 ≤ E * (j' * U) := by positivity
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    nlinarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun τ _ => key τ).trans (le_of_eq ?_))
  rw [spread, Finset.mul_sum, Finset.mul_sum]
end RootFieldNumerics

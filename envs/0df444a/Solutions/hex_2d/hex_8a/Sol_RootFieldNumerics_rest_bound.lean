-- Prove2me | solution 1 for RootFieldNumerics.rest_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:36:09.964929+00:00
-- url     : https://prove2.me/submissions/e42db864-a4ac-4ee7-8bbc-4c64e8cf89ba

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_a5.hex_06.Def_Development_WeilBound_CoreStatements_FlagImmersions_RestTermBoundConvergent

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
namespace RootFieldNumerics
theorem _root_.solution (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (k : ℕ) (Q : RP Ψ N) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (p : ℕ) (fr : ℕ → Ψ ⊕ Ψ), 2 ≤ p →
      |restTerm j p fr k Q| ≤ c * Real.log p / (p : ℝ) ^ 2 := by
  set M : ℝ := ∑ σ : Ψ ⊕ Ψ, |degFl (pLie j (k - 1) σ * Q)| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMle : ∀ σ, |degFl (pLie j (k - 1) σ * Q)| ≤ M := fun σ =>
    Finset.single_le_sum (f := fun σ => |degFl (pLie j (k - 1) σ * Q)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ σ)
  refine ⟨2 * k * M, by positivity, fun p fr hp => ?_⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  unfold restTerm
  split_ifs with hk
  · set r : ℝ := ((p : ℝ) ^ k)⁻¹ with hr
    have hr0 : 0 ≤ r := by positivity
    have hpk : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
    have hp4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have hr1 : r ≤ ((p : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hpk
    have hr2 : r ≤ 1 / 2 := by
      refine hr1.trans ?_
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hs : HasSum (fun n : ℕ => (r * M) * (1 / 2 : ℝ) ^ n) ((r * M) * 2) :=
      hasSum_geometric_two.mul_left _
    have hb : ‖∑' n : ℕ, r ^ (n + 1) * degFl (pLie j (k - 1) (fr n) * Q)‖ ≤ (r * M) * 2 := by
      refine tsum_of_norm_bounded hs fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ (n + 1)), pow_succ]
      have h1 : r ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hr0 hr2 n
      calc r ^ n * r * |degFl (pLie j (k - 1) (fr n) * Q)| ≤ (1 / 2 : ℝ) ^ n * r * M := by
            gcongr
            exact hMle _
        _ = _ := by ring
    rw [Real.norm_eq_abs] at hb
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.log p * (k : ℝ))]
    calc Real.log p * (k : ℝ) * |∑' n : ℕ, r ^ (n + 1) * degFl (pLie j (k - 1) (fr n) * Q)|
        ≤ Real.log p * (k : ℝ) * ((((p : ℝ) ^ 2)⁻¹ * M) * 2) := by
          gcongr
          refine hb.trans ?_
          gcongr
      _ = _ := by ring
  · rw [abs_zero]
    positivity
end RootFieldNumerics

-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.EGaussK.norm_unif_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:35:12.348283+00:00
-- url     : https://prove2.me/submissions/0af8360f-a558-4f19-afd4-3508e504deb2

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_b5.hex_e8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementGK
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7
open Formalism.DworkPowerSeriesWeights (Integral mvExp frameJet jetPair minorProd)
open Formalism.GrowthSums (gamP rhoP gainG excessGain)
open Formalism.InvariantFactorPaths.G7.EGaussK
open EGauss
namespace Formalism.InvariantFactorPaths.G7.EGaussK
theorem _root_.solution {K : Type} [NormedField K] {p : ℕ} [hp : Fact p.Prime]
    (hn : ‖(p : K)‖ = (p : ℝ)⁻¹) {ϖ : K} (hϖ : ϖ ^ (p ^ 2 - 1) = (p : K))
    (d : ℕ) : ‖ϖ ^ d‖ = (p : ℝ) ^ (-(rhoP p * d)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h1p : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have hN : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1p, Nat.cast_pow, Nat.cast_one]
  have hNpos : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hNne : p ^ 2 - 1 ≠ 0 := by
    intro h
    have h0 : ((p ^ 2 - 1 : ℕ) : ℝ) = 0 := by rw [h]; simp
    rw [hN] at h0
    linarith
  have key : ‖ϖ‖ = (p : ℝ) ^ (-(rhoP p)) := by
    have h1 : ‖ϖ‖ ^ (p ^ 2 - 1) = (p : ℝ)⁻¹ := by rw [← norm_pow, hϖ, hn]
    have h2 : ((p : ℝ) ^ (-(rhoP p))) ^ (p ^ 2 - 1) = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, hN]
      unfold rhoP
      rw [neg_mul, one_div, inv_mul_cancel₀ hNpos.ne', Real.rpow_neg_one]
    have h3 : ‖ϖ‖ ^ (p ^ 2 - 1) = ((p : ℝ) ^ (-(rhoP p))) ^ (p ^ 2 - 1) := h1.trans h2.symm
    have hx : (0 : ℝ) ≤ (p : ℝ) ^ (-(rhoP p)) := Real.rpow_nonneg hp0.le _
    first
      | exact (pow_left_inj₀ (norm_nonneg _) hx hNne).1 h3
      | exact (pow_left_inj (norm_nonneg _) hx hNne).1 h3
  rw [norm_pow, key, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
  congr 1
  ring
end Formalism.InvariantFactorPaths.G7.EGaussK

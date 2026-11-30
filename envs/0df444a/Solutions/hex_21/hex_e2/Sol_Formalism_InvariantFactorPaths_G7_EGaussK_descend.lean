-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.EGaussK.descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:03:27.367248+00:00
-- url     : https://prove2.me/submissions/3ceaf19a-2737-4b6c-b37f-2db6f9983e48

import Mathlib
import Definitions.hex_b9.hex_c5.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementE
import Definitions.hex_b5.hex_e8.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_StatementGK
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Theorems.hex_02.hex_63.Thm_Formalism_InvariantFactorPaths_G7_EGaussK_norm_unif_pow
import Theorems.hex_e4.hex_de.Thm_Formalism_InvariantFactorPaths_G7_DeterminantJetScaling_norm_unif_pow
import Theorems.hex_bc.hex_bd.Thm_Formalism_InvariantFactorPaths_G7_norm_unif_pow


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
    (d : ℕ) (g : ℝ) (x y : K) (hxy : x = ϖ ^ d * y)
    (hx : ‖x‖ ≤ (p : ℝ) ^ (-(g + rhoP p * d))) : ‖y‖ ≤ (p : ℝ) ^ (-g) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [hxy, norm_mul, norm_unif_pow hn hϖ d] at hx
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(rhoP p * d)) := Real.rpow_pos_of_pos hp0 _
  have hsplit : (p : ℝ) ^ (-(g + rhoP p * d)) = (p : ℝ) ^ (-(rhoP p * d)) * (p : ℝ) ^ (-g) := by
    rw [← Real.rpow_add hp0]
    congr 1
    ring
  rw [hsplit] at hx
  exact le_of_mul_le_mul_left hx hpos
end Formalism.InvariantFactorPaths.G7.EGaussK

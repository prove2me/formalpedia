-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOnNhd_raiseCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:22:49.90966+00:00
-- url     : https://prove2.me/submissions/7532b64f-9720-4778-b9ea-f9f8eb5ab946

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {Ω : Set 𝔼} (m : ℕ) {a : (k : ℕ) → (Fin k → Fin n) → 𝔼 → ℂ}
    (ha : ∀ k J, AnalyticOnNhd ℝ (a k J) Ω) (k : ℕ) (J : Fin k → Fin n) :
    AnalyticOnNhd ℝ (raiseCoeff m a k J) Ω := by
  by_cases hk : k ≤ m
  · have e : raiseCoeff m a k J = a k J := by funext x; simp [raiseCoeff, hk]
    rw [e]; exact ha k J
  · have e : raiseCoeff m a k J = fun _ => 0 := by funext x; simp [raiseCoeff, hk]
    rw [e]; exact analyticOnNhd_const
end GroundTheory.Automorphic.Sobolev

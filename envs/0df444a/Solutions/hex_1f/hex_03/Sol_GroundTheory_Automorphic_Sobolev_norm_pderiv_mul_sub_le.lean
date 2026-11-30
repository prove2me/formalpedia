-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_pderiv_mul_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:45.89481+00:00
-- url     : https://prove2.me/submissions/7b3c3fae-1383-473f-b70f-5836d5bd778d

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Theorems.hex_a9.hex_76.Thm_GroundTheory_Automorphic_Sobolev_hsD_mul_sub_le
import Theorems.hex_92.hex_e4.Thm_GroundTheory_Automorphic_Sobolev_dT_const_mul
import Theorems.hex_35.hex_d1.Thm_GroundTheory_Automorphic_Sobolev_dT_sub
import Theorems.hex_9d.hex_b4.Thm_GroundTheory_Automorphic_Sobolev_norm_iteratedFDeriv_le_hsD
import Theorems.hex_86.hex_96.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_le
import Theorems.hex_44.hex_ec.Thm_P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (α : Fin n → ℕ) (x : 𝔼) :
    ‖pderiv α (fun y ↦ f y * g y) x - f x * pderiv α g x‖ ≤
      ∑ ij ∈ (antidiagonal (mabs α)).filter (fun ij ↦ 0 < ij.1),
        ((mabs α).choose ij.1 : ℝ) * hsD ij.1 f x * hsD ij.2 g x := by
  have e : pderiv α (fun y ↦ f y * g y) x - f x * pderiv α g x =
      pderiv α (fun y ↦ f y * g y - f x * g y) x := by
    rw [pderiv_eq_dT', pderiv_eq_dT', pderiv_eq_dT', dT_sub (hf.mul hg) (contDiff_const.mul hg),
      dT_const_mul hg]
  rw [e]
  exact ((norm_pderiv_le _ α x).trans (norm_iteratedFDeriv_le_hsD _ _ x)).trans
    (hsD_mul_sub_le hf hg _ x)
end GroundTheory.Automorphic.Sobolev

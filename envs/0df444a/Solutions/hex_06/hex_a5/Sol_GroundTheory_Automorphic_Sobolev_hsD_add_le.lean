-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:32:37.090163+00:00
-- url     : https://prove2.me/submissions/5d32b66c-c6ac-49a4-a6f5-a3f3a9bf8cb2

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_f4.hex_3b.Thm_GroundTheory_Automorphic_Sobolev_hsD_eq_norm
import Theorems.hex_53.hex_76.Thm_GroundTheory_Automorphic_Sobolev_hsVec_add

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
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : 𝔼) :
    hsD k (fun y ↦ f y + g y) x ≤ hsD k f x + hsD k g x := by
  simp_rw [hsD_eq_norm, hsVec_add hf hg]
  exact norm_add_le _ _
end GroundTheory.Automorphic.Sobolev

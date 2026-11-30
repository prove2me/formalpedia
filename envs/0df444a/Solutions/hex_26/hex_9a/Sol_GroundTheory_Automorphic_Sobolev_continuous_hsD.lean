-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.continuous_hsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:29:16.135793+00:00
-- url     : https://prove2.me/submissions/fcede77f-21fb-4a9e-9cb9-1b41d3971be9

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_71.hex_35.Thm_GroundTheory_Automorphic_Sobolev_contDiff_pdT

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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) : Continuous (hsD k f) := by
  have h : ∀ J : Fin k → Fin n, Continuous (pdT J f) := fun J ↦ (contDiff_pdT hf J).continuous
  unfold hsD
  fun_prop
end GroundTheory.Automorphic.Sobolev

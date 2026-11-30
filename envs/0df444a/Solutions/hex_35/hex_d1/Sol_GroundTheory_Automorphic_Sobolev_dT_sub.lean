-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:18:08.55091+00:00
-- url     : https://prove2.me/submissions/b0a30057-1ae3-42ec-9106-20332c8f03ce

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_b2.hex_1a.Thm_GroundTheory_Automorphic_Sobolev_contDiffAt_nat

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
theorem _root_.solution {f g : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {k : ℕ}
    (v : Fin k → 𝔼) : dT v (fun y ↦ f y - g y) = fun x ↦ dT v f x - dT v g x := by
  funext x
  have h : (fun y ↦ f y - g y) = f - g := rfl
  rw [dT, h, iteratedFDeriv_sub_apply (contDiffAt_nat hf k x) (contDiffAt_nat hg k x)]
  rfl
end GroundTheory.Automorphic.Sobolev

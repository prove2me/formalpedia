-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.analyticOnNhd_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:21:09.080092+00:00
-- url     : https://prove2.me/submissions/75778271-9b4e-451d-be42-b606ae3326e9

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp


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
theorem _root_.solution {Ω : Set 𝔼} {c : 𝔼 → 𝔼} (hc : AnalyticOnNhd ℝ c Ω) (j : Fin n) :
    AnalyticOnNhd ℝ (fun x => ((c x j : ℝ) : ℂ)) Ω := by
  have h1 : AnalyticOnNhd ℝ ((Complex.ofRealCLM.comp (EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ)) ∘ c)
      Ω :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj j : 𝔼 →L[ℝ] ℝ)).analyticOnNhd _).comp hc
      (Set.mapsTo_univ _ _)
  exact h1
end GroundTheory.Automorphic.Sobolev

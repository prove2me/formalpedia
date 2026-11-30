-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CfFJ.fam_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:54.988791+00:00
-- url     : https://prove2.me/submissions/cb38335d-2031-44d2-ba77-59e9fd52f9de

import Mathlib
import Definitions.hex_52.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CircleZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CfFJ
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {U : Set ℂ}
namespace GlobalTheory.CompanionTheory.CfFJ
theorem _root_.solution : Fam (X := X) univ (fun w _ => w) where
  cont := continuous_fst.continuousOn
  hol _ := differentiableOn_id
  bd K _ hc := by
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn continuousOn_id
    exact ⟨B, fun w hw _ => hB w hw⟩
end GlobalTheory.CompanionTheory.CfFJ

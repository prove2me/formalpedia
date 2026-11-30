-- Prove2me | solution 1 for GlobalTheory.T.section_pullback_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:53.907737+00:00
-- url     : https://prove2.me/submissions/f19a61e8-5716-4acd-aa79-e5c698a0f085

import Mathlib
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphicStatement
import Theorems.hex_ec.hex_7c.Thm_GlobalTheory_isSection_pullback_holoMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : FinHolAtlas d X)
    (B : FinHolAtlas n Y) (μ : Y → X) (hμ : HoloMap B A μ) (L : LocPot X) (s : X → X → ℂ),
    IsSection A L s → IsSection B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) := by
  first | exact @GlobalTheory.isSection_pullback_holoMap | exact GlobalTheory.isSection_pullback_holoMap | (intros; apply GlobalTheory.isSection_pullback_holoMap <;> assumption)
end _root_.GlobalTheory.T

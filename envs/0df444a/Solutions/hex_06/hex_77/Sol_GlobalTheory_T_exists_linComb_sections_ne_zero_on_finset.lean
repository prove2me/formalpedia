-- Prove2me | solution 1 for GlobalTheory.T.exists_linComb_sections_ne_zero_on_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:37.332797+00:00
-- url     : https://prove2.me/submissions/a31f5905-4455-49eb-9ef0-2a928f151100

import Mathlib
import Definitions.hex_6f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinCombSectionsNeZeroOnFinset
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_05.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinCombSectionsNeZeroOnFinsetStatement
import Theorems.hex_54.hex_fb.Thm_GlobalTheory_OTY_exists_linComb_ne_zero_on_finset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (L : La) (N : ℕ) (s : Fin N → ι → Y → ℂ) (T : Finset Y), (∀ k, A.IsSec L (s k)) → (∀ P ∈ T, P ∉ A.zeroSet s) → ∃ s' : ι → Y → ℂ, A.IsSec L s' ∧ (∀ P ∈ T, s' (A.pick P) P ≠ 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ y, A.nsq L s' y ≤ C * A.sqn L s y := by
  first | exact @GlobalTheory.OTY.exists_linComb_ne_zero_on_finset | exact GlobalTheory.OTY.exists_linComb_ne_zero_on_finset | (intros; apply GlobalTheory.OTY.exists_linComb_ne_zero_on_finset <;> assumption)
end _root_.GlobalTheory.T

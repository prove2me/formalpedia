-- Prove2me | solution 1 for GlobalTheory.T.exists_pos_add_nsmul_of_levi_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:32:17.198388+00:00
-- url     : https://prove2.me/submissions/b00dbb38-b542-4639-b5aa-0e823e305f48

import Mathlib
import Definitions.hex_9a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiposAddSmul
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_56.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiposAddSmulStatement
import Theorems.hex_26.hex_65.Thm_GlobalTheory_SemiPosLarge_semipos_add_smul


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
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ H G : La, (∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ, ξ ≠ 0 → 0 < A.leviAt i (A.ph H i) y ξ) → ∃ k0 : ℕ, ∀ k ≥ k0, A.Pos (G + k • H) (fun _ => 0) := by
  first | exact @GlobalTheory.SemiPosLarge.semipos_add_smul | exact GlobalTheory.SemiPosLarge.semipos_add_smul | (intros; apply GlobalTheory.SemiPosLarge.semipos_add_smul <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for PositivityTheory.jumpWindows.LatticeLastEntry.exists_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:48:43.00104+00:00
-- url     : https://prove2.me/submissions/d6a92f64-e4be-45d2-bd3a-3e3672ead57a

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
import Theorems.hex_c1.hex_cf.Thm_PositivityTheory_jumpWindows_LatticeLastEntry_exists_le_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.LatticeLastEntry
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type} [Fintype ι]
namespace PositivityTheory.jumpWindows.LatticeLastEntry
theorem _root_.solution {W : Set (ι → F)} (hW : W ∈ 𝓝 (0 : ι → F)) (t : ι) :
    ∃ r : F, r ≠ 0 ∧ ((lat (valuation F r) : AddSubgroup (ι → F)) : Set (ι → F)) ⊆ W := by
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I, s, hs, hsW⟩ := hW
  have hs' : ∀ i, ∃ r : F, r ≠ 0 ∧ {x : F | valuation F x ≤ valuation F r} ⊆ s i := fun i =>
    exists_le_sub (hs i)
  choose r hr0 hrs using hs'
  have : Nonempty ι := ⟨t⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i => valuation F (r i))
  refine ⟨r i0, hr0 i0, fun y hy => hsW fun i _ => hrs i ((hy i).trans (hi0 i))⟩
end PositivityTheory.jumpWindows.LatticeLastEntry

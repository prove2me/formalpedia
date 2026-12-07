-- Prove2me | solution 2 for PositivityTheory.jumpWindows.LatticeLastEntry.mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:53.991651+00:00
-- url     : https://prove2.me/submissions/02d16a83-602e-4d7e-a637-00f92cd97c16

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_30.hex_14.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LatticeLastEntry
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
theorem solution {γ : ValueGroupWithZero F} {y : ι → F} : y ∈ (lat γ : AddSubgroup (ι → F)) ↔ ∀ t, valuation F (y t) ≤ γ := by 
  exact Iff.rfl

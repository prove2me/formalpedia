-- Prove2me | solution 3 for PositivityTheory.jumpWindows.LatticeLastEntry.mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:55.781156+00:00
-- url     : https://prove2.me/submissions/9acb6ed6-d9a6-4af9-bf4e-dee2fd09ac24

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold AddSubgroup; try unfold valuation; first | tauto | simp_all | grind | aesop)

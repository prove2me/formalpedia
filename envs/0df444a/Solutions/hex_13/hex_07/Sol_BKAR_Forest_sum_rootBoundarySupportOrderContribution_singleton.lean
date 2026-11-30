-- Prove2me | solution 1 for BKAR.Forest.sum_rootBoundarySupportOrderContribution_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:34:48.440172+00:00
-- url     : https://prove2.me/submissions/a7f479b5-941b-4d8a-ab8e-b371c5a48ac8

import Definitions.hex_0f.hex_11.Def_BKAR_OrderedAssembly_AllBranchesFiberBridge_Core
import Definitions.hex_c4.hex_d1.Def_BKAR_OrderedAssembly_AllBranchesFiberBridge_LowRank
import Theorems.hex_ed.hex_49.Thm_BKAR_Forest_rootBoundarySupportOrderContribution_singleton_eq_zero_of_edges_ne_singleton
import Theorems.hex_16.hex_5c.Thm_BKAR_ForestIndex_ext
import Theorems.hex_55.hex_23.Thm_BKAR_ForestIndex_singleton_edges
import Theorems.hex_8b.hex_e5.Thm_BKAR_Forest_rootBoundarySupportOrderContribution_singleton_eq_orderedContribution


set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (choices : ActiveExtensionChoice V)
    (a : Edge V) (ρ : (Edge V → ℝ) → ℝ) :
    Finset.sum (Finset.univ : Finset (ForestIndex V))
        (fun I => rootBoundarySupportOrderContribution choices ρ I [a]) =
      (choices (Forest.empty V) (emptyActiveEdge a)).forest.orderedContribution
        [a] ρ := by
  classical
  rw [Finset.sum_eq_single_of_mem (ForestIndex.singleton a)
    (Finset.mem_univ (ForestIndex.singleton a))]
  · exact rootBoundarySupportOrderContribution_singleton_eq_orderedContribution
      choices a ρ
  · intro I _ hne
    exact
      rootBoundarySupportOrderContribution_singleton_eq_zero_of_edges_ne_singleton
        choices a ρ I (by
          intro hIedges
          apply hne
          apply ForestIndex.ext
          rw [hIedges, ForestIndex.singleton_edges])
end BKAR.Forest

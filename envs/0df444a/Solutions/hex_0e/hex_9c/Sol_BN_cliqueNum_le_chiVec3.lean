-- Prove2me | solution 1 for BN.cliqueNum_le_chiVec3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:43:35.542509+00:00
-- url     : https://prove2.me/submissions/e607a16e-2631-48e5-8e43-e4f6da5aa5ae

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_46.hex_9c.Thm_BN_bddAbove_image_inner_chiVec3
import Theorems.hex_4b.hex_3b.Thm_BN_chiVec3Feasible_cliqueGram
import Theorems.hex_b6.hex_2b.Thm_BN_inner_cliqueGram
import Theorems.hex_da.hex_22.Thm_BN_SimpleGraph_one_le_cliqueNum


set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution [Nonempty V] :
    (G.cliqueNum : ℝ) ≤ chiVec3 G := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hne : s.Nonempty := by
    have : 1 ≤ s.card := by
      rw [hs.card_eq]
      exact SimpleGraph.one_le_cliqueNum G
    exact Finset.one_le_card.mp this
  have hmem : inner (cliqueGram s) (cliqueGram s) ∈
      (fun X : Matrix V V ℝ => inner X X) '' {X | ChiVec3Feasible G X} :=
    ⟨cliqueGram s, chiVec3Feasible_cliqueGram hs.isClique hne, rfl⟩
  have hle : inner (cliqueGram s) (cliqueGram s) ≤ chiVec3 G :=
    le_csSup bddAbove_image_inner_chiVec3 hmem
  rwa [inner_cliqueGram hne, hs.card_eq] at hle
end BN

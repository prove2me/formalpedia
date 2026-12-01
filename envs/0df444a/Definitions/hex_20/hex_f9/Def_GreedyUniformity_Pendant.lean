-- Prove2me | Definitions.hex_20.hex_f9.Def_GreedyUniformity_Pendant
-- name    : GreedyUniformity_Pendant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:53:22.377189+00:00
-- url     : https://prove2.me/theorems/20f92b5d-532b-5ecf-a8b6-35dfdeeda2e6
-- title:
--   Pendant
-- statement:
--   Definitions and structural lemmas for Pendant, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Pendant.lean

module
public import Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
section Pendant
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def pendantLeaves (y z : V) : Finset V :=
  (G.neighborFinset y).erase z
def pendantR (y z : V) : Finset V :=
  Finset.univ \ insert y (pendantLeaves G y z)
def pendantF (y z : V) : Finset V :=
  (pendantR G y z).erase z
noncomputable def maximalIndependentSetsContaining (y : V) : Finset (Finset V) := by
  classical
  exact (maximalIndependentSets G).filter fun I => y ∈ I
noncomputable def maximalIndependentSetsExcluding (y : V) : Finset (Finset V) := by
  classical
  exact (maximalIndependentSets G).filter fun I => y ∉ I
end Pendant
end GreedyUniformity



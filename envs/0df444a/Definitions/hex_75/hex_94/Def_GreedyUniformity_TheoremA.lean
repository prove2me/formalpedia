-- Prove2me | Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
-- name    : GreedyUniformity_TheoremA
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:00:59.689045+00:00
-- url     : https://prove2.me/theorems/7594c348-e953-5301-844e-4644e3dec0f3
-- title:
--   Theorem A
-- statement:
--   Definitions and structural lemmas for Theorem A, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
def IsK1OrK2 (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g (⊤ : SimpleGraph (Fin 1))) ∨
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 2)))
end GreedyUniformity



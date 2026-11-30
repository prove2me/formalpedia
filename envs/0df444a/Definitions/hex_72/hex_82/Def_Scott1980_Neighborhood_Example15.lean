-- Prove2me | Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
-- name    : Scott1980_Neighborhood_Example15
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:10:43.624233+00:00
-- url     : https://prove2.me/theorems/7282c67c-a4d8-5095-a34b-65f34a91cca5
-- title:
--   Example15
-- statement:
--   Definitions and structural lemmas for Example15, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example15.lean

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
set_option autoImplicit true
namespace Scott1980.Neighborhood.Example15
open NeighborhoodSystem
abbrev Token := Fin 4
def master : Set Token := Set.univ
def P4Mem (X : Set Token) : Prop := X.Nonempty
theorem P4_master_mem : P4Mem master := by
  rw [master]; exact Set.univ_nonempty
theorem P4_master_nonempty : master.Nonempty := by
  exact ⟨0, Set.mem_univ 0⟩
theorem P4_inter_mem {X Y Z : Set Token} (_hX : P4Mem X) (_hY : P4Mem Y)
    (hZ : P4Mem Z) (hZsub : Z ⊆ X ∩ Y) : P4Mem (X ∩ Y) :=
  hZ.mono hZsub
theorem P4_sub_master {X : Set Token} (_h : P4Mem X) : X ⊆ master :=
  Set.subset_univ _
def neighborhoodSystem : NeighborhoodSystem Token where
  mem := P4Mem
  master := master
  master_nonempty := P4_master_nonempty
  master_mem := P4_master_mem
  inter_mem := P4_inter_mem
  sub_master := P4_sub_master
instance P4_countable : Countable {S : Set Token // neighborhoodSystem.mem S} :=
  inferInstance
end Scott1980.Neighborhood.Example15



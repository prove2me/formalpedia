-- Prove2me | solution 1 for Scott1972.ContinuousLattice.wayBelow_finset_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:38:38.379164+00:00
-- url     : https://prove2.me/submissions/3c23fcb3-72ae-4a1b-a789-924c25cab902

import Definitions.hex_9f.hex_e3.Def_Scott1972_ContinuousLattice_ScottMaps
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.FixedPoints
import Definitions.hex_83.hex_2a.Def_Scott1972_ContinuousLattice_FunctionSpaces
import Theorems.hex_de.hex_11.Thm_Scott1972_ContinuousLattice_WayBelow_sup
import Theorems.hex_a5.hex_d4.Thm_Scott1972_ContinuousLattice_bot_wayBelow


set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Set Topology TopologicalSpace
universe u v
variable {X Y D D' D'' D₀ D₀' D₁ D₁' : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y]
variable [CompleteLattice D] [CompleteLattice D'] [CompleteLattice D'']
variable [CompleteLattice D₀] [CompleteLattice D₀'] [CompleteLattice D₁] [CompleteLattice D₁']
namespace Scott1972.ContinuousLattice
theorem _root_.solution {ι L : Type*} [CompleteLattice L] {s : Finset ι} {f : ι → L} {g : L}
    (h : ∀ i ∈ s, f i ≪ g) : s.sup f ≪ g :=
  Finset.sup_induction (p := fun a => a ≪ g) (bot_wayBelow g) (fun _ ha _ hb => ha.sup hb) h
end Scott1972.ContinuousLattice

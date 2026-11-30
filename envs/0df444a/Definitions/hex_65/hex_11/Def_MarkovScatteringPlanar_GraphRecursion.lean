-- Prove2me | Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
-- name    : MarkovScatteringPlanar_GraphRecursion
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:13:13.210136+00:00
-- url     : https://prove2.me/theorems/6511be5a-d2e9-44c0-861a-4f6beb81d957
-- title:
--   Planar scattering definitions and support in GraphRecursion
-- statement:
--   Defines additivity over separated vertex sets and the nonvanishing condition on nonempty subsets.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/GraphRecursion.lean

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle

/-!
# The component deletion formula

For a finite set of vertices, `orderSum` sums over every ordering. The graph
lets us evaluate the same expression by deleting one vertex and multiplying
the answers for the connected components that remain. Only slack values on
subsets of the given vertices enter the theorem.
-/

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V] [Field K]

/-- The slack adds on disjoint sets with no edge between them. -/
def AdditiveOn (G : SimpleGraph V) (D : Finset V → K) (S : Finset V) : Prop :=
  ∀ ⦃A B : Finset V⦄, A ∪ B ⊆ S → Separated G A B → D (A ∪ B) = D A + D B

/-- All nonempty subsets of `S` have nonzero slack. -/
def NonzeroOn (D : Finset V → K) (S : Finset V) : Prop :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → T.Nonempty → D T ≠ 0

theorem AdditiveOn.mono {G : SimpleGraph V} {D : Finset V → K} {S T : Finset V}
    (h : AdditiveOn G D S) (hT : T ⊆ S) : AdditiveOn G D T :=
  fun _ _ hAB hsep => h (hAB.trans hT) hsep

omit [DecidableEq V] in
theorem NonzeroOn.mono {D : Finset V → K} {S T : Finset V}
    (h : NonzeroOn D S) (hT : T ⊆ S) : NonzeroOn D T :=
  fun _ hU => h (hU.trans hT)

end MarkovScattering



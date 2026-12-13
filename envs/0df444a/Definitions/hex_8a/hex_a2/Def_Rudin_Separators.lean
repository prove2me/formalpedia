-- Prove2me | Definitions.hex_8a.hex_a2.Def_Rudin_Separators
-- name    : Rudin_Separators
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:09.862298+00:00
-- url     : https://prove2.me/theorems/8aa2f9a6-a42f-590e-8fa9-e93253125361
-- title:
--   Separators of a set
-- statement:
--   Defines `IsSeparator K F`: $F$ is a closed subset of $K$ and $K \setminus F$ is covered by two disjoint open sets, each meeting $K \setminus F$. In a completely normal space this is Rudin's notion of a separating set (a closed $F \subseteq K$ with $K \setminus F$ not connected).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Separators.lean

import Mathlib

open Set Topology

namespace Erdos910.Rudin

variable {E : Type*} [TopologicalSpace E]

/-- `F` is a separator of `K`: `F` is a closed subset of `K` and `K \ F` is covered by two
disjoint open sets, each of which meets `K \ F`. (This is Rudin's "separating set", see
`isSeparator_iff`.) -/
def IsSeparator (K F : Set E) : Prop :=
  IsClosed F ∧ F ⊆ K ∧ ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
    K \ F ⊆ U ∪ V ∧ ((K \ F) ∩ U).Nonempty ∧ ((K \ F) ∩ V).Nonempty

end Erdos910.Rudin



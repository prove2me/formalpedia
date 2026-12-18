-- Prove2me | Definitions.hex_ec.hex_9a.Def_KidneyCore_HasTypeRepresentation
-- name    : KidneyCore_HasTypeRepresentation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:30:09.246486+00:00
-- url     : https://prove2.me/theorems/ec9aa148-3971-50e4-a642-42cecbee82b9
-- title:
--   Deterministic directed graph type representation
-- statement:
--   A directed compatibility graph has a representation with $t$ types when there is a type carrier of cardinality $t$ and a vertex labeling for which adjacency is constant on every ordered pair of type classes.
-- source:
--   arXiv:2602.10725v2, Type representation (Appendix D.1)

import Definitions.hex_ed.hex_12.Def_KidneyCore_CompatibilityGraph

namespace KidneyCore

/-- A directed type representation: adjacency is constant on every ordered pair of type classes,
and exactly `t` types are used as the carrier. -/
def HasTypeRepresentation {V : Type*} (G : CompatibilityGraph V) (t : ℕ) : Prop :=
  ∃ T : Type, ∃ _ : Finite T, Nat.card T = t ∧ ∃ label : V → T,
    ∀ u v u' v', label u = label u' → label v = label v' →
      (G.edge u v ↔ G.edge u' v')

end KidneyCore



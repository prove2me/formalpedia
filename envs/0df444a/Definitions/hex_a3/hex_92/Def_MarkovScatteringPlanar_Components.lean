-- Prove2me | Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
-- name    : MarkovScatteringPlanar_Components
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:12:37.401772+00:00
-- url     : https://prove2.me/theorems/a392e80e-ae34-59c6-8364-431cdf3905e1
-- title:
--   Planar scattering definitions and support in Components
-- statement:
--   Finite connected components of an induced graph, with the separation facts used to split sums over connected components.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/45bd0fd033cb157d155bc20c6c71dd09b4ed55f6/MarkovScattering/Components.lean

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Union

namespace MarkovScattering

variable {V : Type*}

/-- Two vertex sets are separated if they are disjoint and have no edges between them. -/
def Separated (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

variable [DecidableEq V]

end MarkovScattering



-- Prove2me | Definitions.hex_7a.hex_bf.Def_Prove2MeHalfOverlap
-- name    : Prove2MeHalfOverlap
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:23.630403+00:00
-- url     : https://prove2.me/theorems/7abf8eab-6714-5ef2-80cc-a9940f603383
-- title:
--   Erdős–Galvin–Hajnal half-overlap hypergraphs on aleph two — definitions
-- statement:
--   The vertex type represents aleph two and the color type represents aleph one. A coloring is proper if every finite hyperedge has two vertices of different colors.
-- source:
--   Erdős, Galvin and Hajnal, On set systems having large chromatic number and not containing prescribed subsystems (1975), Problem 11, §15, https://users.renyi.hu/~p_erdos/1975-24.pdf

import Mathlib

namespace Prove2MeHalfOverlap

abbrev Vertices := (Cardinal.aleph.{0} 2).out
abbrev Colors := (Cardinal.aleph.{0} 1).out

def Proper {V C : Type} (E : Set (Finset V)) (c : V → C) : Prop :=
  ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

end Prove2MeHalfOverlap



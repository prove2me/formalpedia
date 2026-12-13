-- Prove2me | Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes
-- name    : Rudin_Continuum_Boxes
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:19:21.148469+00:00
-- url     : https://prove2.me/theorems/e1f17ecd-07a9-542c-be5a-1b94fdd93c76
-- title:
--   Boxes and G(S) for boxes
-- statement:
--   For a section $U$ defines relatively open sets of heights (`RelOpen`); boxes $(a, b) \times C$ in the coordinates of $U$ with their regions and ends (`Box`, `reg`, `e0`, `e1`), boxes strictly inside $U$ (`Ok`); splittings of a box minus $S$ into two disjoint relatively open sets whose closures contain the two ends (`Split`); and the analogue of $G(S)$ for boxes (`GB`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Boxes.lean

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

/-- An open subset of the heights of `U` (in the subspace topology). -/
def RelOpen (C : Set ℝ) : Prop :=
  C ⊆ heights U ∧ ∀ y ∈ C, ∃ ε > 0, ∀ y' ∈ heights U, |y' - y| < ε → y' ∈ C

end helpers

/-- A box `(a, b) × C` in the chart of a section. -/
structure Box where
  a : ℝ
  b : ℝ
  C : Set ℝ

namespace Box

variable (U : Section Q) (β : Box)

def reg : Set E := (stage U.k).φ '' (Ioo β.a β.b ×ˢ β.C)

def e0 : Set E := (stage U.k).φ '' ({β.a} ×ˢ β.C)

def e1 : Set E := (stage U.k).φ '' ({β.b} ×ˢ β.C)

/-- A box strictly inside `U`. -/
def Ok : Prop := (U.i : ℝ) < β.a ∧ β.a < β.b ∧ β.b < U.j + 1 ∧ RelOpen U β.C

variable {U β}

end Box

/-- A splitting of a box minus `S`. -/
def Split (U : Section Q) (S : Set E) (β : Box) (A' B' : Set E) : Prop :=
  β.reg U \ S = A' ∪ B' ∧ Disjoint A' B' ∧ (∃ O, IsOpen O ∧ A' = Q.I ∩ O) ∧
    (∃ O, IsOpen O ∧ B' = Q.I ∩ O) ∧ β.e0 U ⊆ closure A' ∧ β.e1 U ⊆ closure B'

/-- The analogue of `G(S)` for boxes. -/
def GB (U : Section Q) (S : Set E) (β : Box) : Prop :=
  Disjoint S (β.e0 U ∪ β.e1 U) ∧ ∃ A' B', Split U S β A' B'

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin



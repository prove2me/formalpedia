-- Prove2me | Definitions.hex_89.hex_0a.Def_Rudin_Continua
-- name    : Rudin_Continua
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:35.355554+00:00
-- url     : https://prove2.me/theorems/890aa9b9-2a17-57df-8a93-6789849ed0c5
-- title:
--   Continua, composants and indecomposability
-- statement:
--   Defines a continuum as a compact connected set (`IsContinuum`); the composant of $p$ in $K$, the union of all proper subcontinua of $K$ containing $p$ (`composant`); and an indecomposable continuum, one that is not the union of two proper subcontinua (`IsIndecomposable`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continua.lean

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type*} [MetricSpace E]

/-- A continuum: a compact connected set. -/
def IsContinuum (C : Set E) : Prop := IsCompact C ∧ IsConnected C

/-- The composant of `p` in `K`: the union of all proper subcontinua of `K` containing `p`. -/
def composant (K : Set E) (p : E) : Set E :=
  ⋃₀ {C | IsContinuum C ∧ p ∈ C ∧ C ⊆ K ∧ C ≠ K}

/-- `K` is an indecomposable continuum: it is not the union of two proper subcontinua. -/
def IsIndecomposable (K : Set E) : Prop :=
  IsContinuum K ∧ ∀ A B, IsContinuum A → IsContinuum B → A ∪ B = K → A = K ∨ B = K

variable {K : Set E} {p q : E}

end Erdos910.Rudin



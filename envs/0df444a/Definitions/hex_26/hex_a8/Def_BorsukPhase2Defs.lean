-- Prove2me | Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
-- name    : BorsukPhase2Defs
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T09:14:30.884117+00:00
-- url     : https://prove2.me/theorems/26a82527-8807-5aaa-8995-1d90032b32a7
-- title:
--   Borsuk Theory of Retracts: Hilbert Cube & Local Contractibility (Chapters IV–VII)
-- statement:
--   Phase 2 definitions for Borsuk’s *Theory of Retracts* (Chapters IV–VII): the Hilbert cube $Q = [0,1]^{\mathbb{N}}$ (`HilbertCube`) with the product topology, and local contractibility (`IsLocallyContractible`).
-- source:
--   Karol Borsuk, Theory of Retracts, Monografie Matematyczne Vol. 44, PWN, 1967, Chapters IV–VII.

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Homotopy.Basic

namespace BorsukRetracts

/-- The Hilbert cube `Q = [0,1]^ℕ` with the product topology. -/
def HilbertCube : Type := ℕ → Set.Icc (0 : ℝ) 1

instance : TopologicalSpace HilbertCube := inferInstanceAs (TopologicalSpace (ℕ → Set.Icc (0 : ℝ) 1))

/-- A topological space `X` is locally contractible if every neighborhood `U` of `x : X`
contains an open neighborhood `V` of `x` that is contractible in `U` (the inclusion `V → U`
is null-homotopic). -/
def IsLocallyContractible (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ hVU : V ⊆ U,
      ∃ u₀ : U, ContinuousMap.Homotopic
        ⟨fun v : V => ⟨v.1, hVU v.2⟩, continuous_subtype_val.subtype_mk _⟩
        (ContinuousMap.const V u₀)

end BorsukRetracts



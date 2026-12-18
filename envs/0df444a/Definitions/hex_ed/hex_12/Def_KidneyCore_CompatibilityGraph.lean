-- Prove2me | Definitions.hex_ed.hex_12.Def_KidneyCore_CompatibilityGraph
-- name    : KidneyCore_CompatibilityGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:26:07.083601+00:00
-- url     : https://prove2.me/theorems/ed120d44-1084-5a24-83ce-0cbc013c47fe
-- title:
--   Partition exchange economies, bounded directed cycles, and integral exchanges
-- statement:
--   A finite partition exchange economy has organizations with disjoint vertex endowments, encoded by a unique owner for every vertex. Utility-bearing vertices are donor-patient pairs or unpaired patients; the other original vertices are existing altruistic donors. A second flag distinguishes real donors from the dummy donors attached to unpaired patients. Compatibility is directed. A feasible exchange is a finite, vertex-disjoint family of simple directed cycles, each of length between two and the fixed bound $\Delta$.
--
--   **Formalization Note.** The owner function is exactly the disjoint partition $V=\dot\bigcup_iV^i$. Cycles carry their cyclic order, so directed compatibility and the length bound are explicit. `Economy.WellFormed` records the paper's dummy-vertex conventions (p. 6): every altruist has a real donor and its dummy patient is compatible with every other vertex; an unpaired patient's dummy donor is compatible only with altruists' dummy patients. Deterministic results assume it; the random model's realizations satisfy it.
-- source:
--   arXiv:2602.10725v2, Partition exchange economy (Section 2)

import Mathlib

namespace KidneyCore

/-- A directed compatibility graph together with the maximum permitted cycle length. -/
structure CompatibilityGraph (V : Type*) where
  edge : V → V → Prop
  cycleBound : ℕ
  cycleBound_ge_two : 2 ≤ cycleBound

/-- The cyclic successor on `Fin n`. -/
def cyclicSucc {n : ℕ} (h : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ h⟩

/-- A vertex-simple directed cycle whose length is between two and the graph's cycle bound. -/
structure DirectedCycle {V : Type*} (G : CompatibilityGraph V) where
  length : ℕ
  length_ge_two : 2 ≤ length
  length_le_bound : length ≤ G.cycleBound
  vertex : Fin length → V
  vertex_injective : Function.Injective vertex
  compatible : ∀ i, G.edge (vertex i) (vertex (cyclicSucc (by omega) i))

namespace DirectedCycle

variable {V : Type*} {G : CompatibilityGraph V}

/-- Whether a directed cycle covers a vertex. -/
def Covers (c : DirectedCycle G) (v : V) : Prop := ∃ i, c.vertex i = v

end DirectedCycle

/-- A feasible exchange: finitely many directed cycles with no shared vertex. -/
structure Exchange {V : Type*} (G : CompatibilityGraph V) where
  cycles : List (DirectedCycle G)
  vertex_disjoint :
    ∀ c₁ ∈ cycles, ∀ c₂ ∈ cycles, c₁ ≠ c₂ →
      ∀ v, ¬(c₁.Covers v ∧ c₂.Covers v)

namespace Exchange

variable {V Org : Type*} {G : CompatibilityGraph V}

/-- Whether an exchange covers a vertex. -/
def Covers (X : Exchange G) (v : V) : Prop := ∃ c ∈ X.cycles, c.Covers v

/-- Every vertex used by the exchange is endowed by a member of `S`. -/
def UsesOnly (owner : V → Org) (S : Set Org) (X : Exchange G) : Prop :=
  ∀ v, X.Covers v → owner v ∈ S

end Exchange

/-- A finite partition exchange economy. The endowment partition is encoded by the owner map;
`utilityBearing` distinguishes patients/pairs from existing altruistic donors. -/
structure Economy (Org V : Type*) where
  graph : CompatibilityGraph V
  owner : V → Org
  utilityBearing : V → Prop
  /-- `true` for a real donor (paired or altruistic), `false` for an unpaired patient's dummy donor. -/
  hasRealDonor : V → Prop

/-- The paper's dummy-vertex conventions for a partition exchange economy (PDF p. 6): an existing
altruistic donor has a real donor and a dummy patient compatible with every other vertex's donor;
an unpaired patient's dummy donor is compatible only with such dummy patients. Self-arcs are
irrelevant to exchanges and are left unconstrained. -/
def Economy.WellFormed {Org V : Type*} (E : Economy Org V) : Prop :=
  (∀ v, ¬ E.utilityBearing v → E.hasRealDonor v) ∧
  (∀ u v, u ≠ v → ¬ E.utilityBearing v → E.graph.edge u v) ∧
  (∀ u v, ¬ E.hasRealDonor u → E.utilityBearing v → ¬ E.graph.edge u v)

end KidneyCore



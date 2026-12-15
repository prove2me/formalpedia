-- Prove2me | Definitions.hex_f8.hex_44.Def_E111_Bridge
-- name    : E111_Bridge
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:12.252958+00:00
-- url     : https://prove2.me/theorems/f8447016-8a08-52e6-bbf7-f9bc1a22f37b
-- title:
--   Definitions from Bridge: Erdos111Statement, bipartiteDistance, chromaticCardinal, hG, Erdos111Statement, bipartizationNumber, chromaticCardinal, h
-- statement:
--   Definitions used in the formal proof of Erdos Problem 111: `Erdos111Statement`, `bipartiteDistance`, `chromaticCardinal`, `hG`, `Erdos111Statement`, `bipartizationNumber`, `chromaticCardinal`, `h`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem111/Erdos111/Bridge.lean

import Mathlib

open Filter Cardinal SimpleGraph Set
open scoped Cardinal

universe u

namespace FC

/-- formal-conjectures: the minimum number of edges to delete from `G` to make it bipartite. -/
noncomputable def bipartiteDistance {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    Set.ncard (G.edgeSet \ H.edgeSet) = k}

/-- formal-conjectures: `h_G(n)`. -/
noncomputable def hG {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Set V, S.ncard = n ∧ bipartiteDistance (G.induce S) = k}

/-- formal-conjectures (`FormalConjecturesForMathlib`): the chromatic cardinal. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal :=
  sInf {κ : Cardinal | ∃ (C : Type u) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}

/-- The statement `erdos_111` of formal-conjectures (vertex types in `Type`). -/
def Erdos111Statement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ_ 1 →
    Filter.Tendsto (fun n : ℕ => (hG G n : ℝ) / n) Filter.atTop Filter.atTop

end FC

namespace Plasma

/-- Plasma: the least number of edges whose deletion leaves the subgraph `H` bipartite. -/
noncomputable def bipartizationNumber {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  sInf {k : ℕ | ∃ D ⊆ H.edgeSet, D.ncard = k ∧ (H.deleteEdges D).coe.IsBipartite}

/-- Plasma: `h G n`. -/
noncomputable def h {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
    bipartizationNumber H = k}

/-- Plasma: the chromatic cardinal. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ α : Type u, Cardinal.mk α = κ ∧ Nonempty (G.Coloring α)}

/-- The statement `Erdos111.erdos_111` of Plasma's `Challenge.lean`, for vertex types in
`Type` (Plasma states it for every universe). -/
def Erdos111Statement : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), chromaticCardinal G = ℵ₁ →
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop

end Plasma

namespace Erdos111Bridge

open Plasma FC

variable {V : Type*} {G : SimpleGraph V}

end Erdos111Bridge

namespace Erdos111Bridge

open Plasma FC

end Erdos111Bridge



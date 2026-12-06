-- Prove2me | Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
-- name    : Tile_ATAM_Paths_Anchored
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:31:59.383973+00:00
-- url     : https://prove2.me/theorems/a3caca11-09a6-407e-831d-ef4734610702
-- title:
--   Tile.ATAM.Paths.Anchored
-- statement:
--   Anchored typed paths: replay and ancestry.
--
--   Definition layer of module `Tile.ATAM.Paths.Anchored` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Paths/Anchored.lean

import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_79.hex_a1.Def_Tile_ATAM_SingletonRoot

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- `P` is anchored at the legal state `α` through the node `parent`: inventory nodes,
vacant in `α`, `parent` occupied in `α` with its tile, and a positive core bond from
`parent` to the first node of `P`. -/
structure Anchored (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) : Prop where
  parent_occupied : α.1 parent.1 = some parent.2
  parent_step : PositiveRouteStep S.glue.interactionLaw parent P.head
  inventory : ∀ n ∈ P.nodes, n.2 ∈ S.tileSet
  vacant : ∀ n ∈ P.nodes, Configuration.Vacant α.1 n.1

/-- Anchoring at the seed state. -/
abbrev SeedAnchored (S : System d Label) (parent : Node d (GluePort Label))
    (P : TypedPath d S.glue.interactionLaw) : Prop :=
  Anchored S S.seedState parent P

/-- A ray anchored at `α` through `parent`. -/
structure RayAnchored (S : System d Label) (α : S.State) (parent : Node d (GluePort Label))
    (r : TypedRay d S.glue.interactionLaw) : Prop where
  parent_occupied : α.1 parent.1 = some parent.2
  parent_step : PositiveRouteStep S.glue.interactionLaw parent (r.node 0)
  inventory : ∀ n, (r.node n).2 ∈ S.tileSet
  vacant : ∀ n, Configuration.Vacant α.1 (r.node n).1

namespace RayAnchored

variable {S : System d Label} {α : S.State} {parent : Node d (GluePort Label)}
  {r : TypedRay d S.glue.interactionLaw}

/-- The stage invariant: after `n` steps exactly the first `n` ray nodes were added. -/
structure Stage (S : System d Label) (α : S.State) (r : TypedRay d S.glue.interactionLaw)
    (n : ℕ) (s : S.State) : Prop where
  placed : ∀ k < n, s.1 (r.node k).1 = some (r.node k).2
  off : ∀ p, (∀ k < n, (r.node k).1 ≠ p) → s.1 p = α.1 p

/-- The node attached to the `n`-th ray node. -/
def stepParent (parent : Node d (GluePort Label)) (r : TypedRay d S.glue.interactionLaw) :
    ℕ → Node d (GluePort Label)
  | 0 => parent
  | k + 1 => r.node k

theorem canAttach (h : RayAnchored S α parent r) (htemperature : S.TemperatureOne)
    {n : ℕ} {s : S.State} (hs : Stage S α r n s) :
    S.CanAttach s (r.node n).1 (r.node n).2 := by
  have hvac : Configuration.Vacant s.1 (r.node n).1 := by
    unfold Configuration.Vacant
    rw [hs.off]
    · exact h.vacant n
    · intro k hk heq
      exact absurd (r.positionsInjective heq) (by omega)
  cases n with
  | zero =>
      have hpar : s.1 parent.1 = some parent.2 := by
        rw [hs.off parent.1 (fun k hk => absurd hk (Nat.not_lt_zero k))]
        exact h.parent_occupied
      exact System.CanAttach.of_positiveRouteStep S htemperature s hpar
        (h.inventory 0) hvac h.parent_step
  | succ k =>
      exact System.CanAttach.of_positiveRouteStep S htemperature s
        (hs.placed k (Nat.lt_succ_self k)) (h.inventory (k + 1)) hvac (r.step k)

theorem stage_succ (h : RayAnchored S α parent r) (htemperature : S.TemperatureOne)
    {n : ℕ} {s : S.State} (hs : Stage S α r n s) :
    Stage S α r (n + 1)
      (S.attachState s (r.node n).1 (r.node n).2 (h.canAttach htemperature hs)) := by
  constructor
  · intro k hk
    rw [S.attachState_val]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have hne : (r.node k).1 ≠ (r.node n).1 := fun heq =>
        absurd (r.positionsInjective heq) (by omega)
      rw [Configuration.place_of_ne s.1 _ hne]
      exact hs.placed k hk
    · exact Configuration.place_same s.1 _ _
  · intro p hp
    rw [S.attachState_val]
    have hne : p ≠ (r.node n).1 := fun heq => hp n (Nat.lt_succ_self n) heq.symm
    rw [Configuration.place_of_ne s.1 _ hne]
    exact hs.off p (fun k hk => hp k (Nat.lt_succ_of_lt hk))

/-- The recursively constructed stages of the anchored-ray omega sequence. -/
noncomputable def stages (h : RayAnchored S α parent r) (htemperature : S.TemperatureOne) :
    (n : ℕ) → {s : S.State // Stage S α r n s}
  | 0 => ⟨α, ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl⟩⟩
  | n + 1 =>
      let s := stages h htemperature n
      ⟨S.attachState s.1 (r.node n).1 (r.node n).2 (h.canAttach htemperature s.2),
        h.stage_succ htemperature s.2⟩

/-- The omega assembly sequence that attaches the ray nodes in order. -/
noncomputable def omegaSequence (h : RayAnchored S α parent r)
    (htemperature : S.TemperatureOne) : S.OmegaSequence α where
  state n := (h.stages htemperature n).1
  start := rfl
  step n := S.canAttach_oneStep _ _ _ _

end RayAnchored

namespace Example

end Example

end Paths

end ATAM

end Tile



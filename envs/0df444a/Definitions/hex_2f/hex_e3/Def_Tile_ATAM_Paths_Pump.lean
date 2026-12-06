-- Prove2me | Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
-- name    : Tile_ATAM_Paths_Pump
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:33:41.710202+00:00
-- url     : https://prove2.me/theorems/2fe37456-a8e6-4361-b8e1-5ab4a596a0c2
-- title:
--   Tile.ATAM.Paths.Pump
-- statement:
--   Pump words.
--
--   Definition layer of module `Tile.ATAM.Paths.Pump` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Paths/Pump.lean

import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*}

namespace TypedPath

variable {law : Model.InteractionLaw PortState}

/-- The pump displacement `Δ = pos P_j − pos P_i`. -/
def pumpVector (P : TypedPath d law) (i j : ℕ) (hi : i < P.nodes.length)
    (hj : j < P.nodes.length) : Position d :=
  (P.nodes[j]).1 - (P.nodes[i]).1

/-- **PUMP1.** The pump word of `P` between `i < j < |P|` (MW17 Definition 2.4). -/
def pumpWord (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)
    (n : ℕ) : Node d PortState :=
  if hn : n ≤ i then P.nodes[n]'(by omega)
  else
    (P.nodes[i + 1 + (n - i - 1) % (j - i)]'(by
        have := Nat.mod_lt (n - i - 1) (show 0 < j - i by omega)
        omega)).translate
      (((n - i - 1) / (j - i)) • P.pumpVector i j (by omega) hj)

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

end TypedPath

/-- The prefix `f[0..r)` of a node sequence is position-simple and vacant in `σ`. -/
def PrefixSimpleAvoiding (σ : Configuration (Position d) (TileType d PortState))
    (f : ℕ → Node d PortState) (r : ℕ) : Prop :=
  (∀ k < r, Configuration.Vacant σ (f k).1) ∧
    ∀ k₁ < r, ∀ k₂ < r, (f k₁).1 = (f k₂).1 → k₁ = k₂

variable {Label : Type*} [DecidableEq Label]

namespace TypedPath

end TypedPath

namespace Example

end Example

end Paths

end ATAM

end Tile



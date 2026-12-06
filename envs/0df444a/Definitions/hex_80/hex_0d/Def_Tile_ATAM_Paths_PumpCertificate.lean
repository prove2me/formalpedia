-- Prove2me | Definitions.hex_80.hex_0d.Def_Tile_ATAM_Paths_PumpCertificate
-- name    : Tile_ATAM_Paths_PumpCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:34:29.349605+00:00
-- url     : https://prove2.me/theorems/800deba0-8f62-4891-8106-cefff02aa68b
-- title:
--   Tile.ATAM.Paths.PumpCertificate
-- statement:
--   Pump certificate: copy separation gives the full seed-anchored pump ray.
--
--   Definition layer of module `Tile.ATAM.Paths.PumpCertificate` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Paths/PumpCertificate.lean

import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace Tile

namespace ATAM

namespace Paths

open Geometry

variable {d : ℕ} {PortState : Type*} {law : Model.InteractionLaw PortState}

namespace TypedPath

section Blocks

variable (P : TypedPath d law) (i j : ℕ) (hij : i < j) (hj : j < P.nodes.length)

/-- The `c`-th half-open copy `B_c`: positions of `q_{i+1+(j−i)c+ρ}`, `ρ < j − i`. -/
def pumpBlock (c : ℕ) : Set (Position d) :=
  {x | ∃ ρ < j - i, (P.pumpWord i j hij hj (i + 1 + ((j - i) * c + ρ))).1 = x}

/-- The retained prefix `K`: positions of `q_n`, `n ≤ i`. -/
def pumpRetained : Set (Position d) :=
  {x | ∃ n ≤ i, (P.pumpWord i j hij hj n).1 = x}

end Blocks

variable {Label : Type*} [DecidableEq Label]

end TypedPath

namespace Example

open TypedPath

/-- The seed state carries the seed (stated at a variable system, then rewritten). -/
theorem seedState_val' {Label : Type*} [DecidableEq Label] (S : System d Label) :
    S.seedState.1 = S.seed := rfl

end Example

end Paths

end ATAM

end Tile



-- Prove2me | Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
-- name    : Tile_MRW20_Definitions
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:36:15.525258+00:00
-- url     : https://prove2.me/theorems/5333868a-6e06-4f2b-b2b9-e978c23791fe
-- title:
--   Tile.MRW20.Definitions
-- statement:
--   MRW20 definitions: fragile and pumpable paths, witness adapters.
--
--   Definition layer of module `Tile.MRW20.Definitions` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Definitions.lean

import Definitions.hex_2f.hex_e3.Def_Tile_ATAM_Paths_Pump
import Definitions.hex_12.hex_81.Def_Tile_ATAM_Paths_Compatible
import Mathlib.Tactic.FinCases

namespace Tile

namespace MRW20

open Geometry ATAM ATAM.Paths ATAM.Paths.TypedWord

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **B4.** A finite typed path is fragile when some finitely produced state conflicts
with it. -/
def FragilePath (S : System d Label) (P : TypedPath d S.glue.interactionLaw) : Prop :=
  ∃ β : S.State, S.FiniteProduces S.seedState β ∧ Conflict β.1 P.nodes

/-- **B4.** A typed ray is fragile when some finitely produced state conflicts with one
of its finite prefixes. -/
def FragileRay (S : System d Label) (R : TypedRay d S.glue.interactionLaw) : Prop :=
  ∃ β : S.State, ∃ n, S.FiniteProduces S.seedState β ∧ Conflict β.1 (R.prefixPath n).nodes

/-- **B10 (Def. 6, anchored form).**  `P` pumps at `i < j` when the whole pump word is the
node sequence of a typed ray anchored at the seed state through some parent: inventory
tiles, every node vacant in the seed, the first node bonded to an occupied seed tile. -/
def PumpsAt (S : System d Label) (P : TypedPath d S.glue.interactionLaw) (i j : ℕ)
    (hij : i < j) (hj : j < P.nodes.length) : Prop :=
  ∃ parent : Node d (GluePort Label), ∃ Q : TypedRay d S.glue.interactionLaw,
    Q.node = P.pumpWord i j hij hj ∧ RayAnchored S S.seedState parent Q

/-- **B10.** A finite path is pumpable when it pumps at some admissible pair `i < j`. -/
def Pumpable (S : System d Label) (P : TypedPath d S.glue.interactionLaw) : Prop :=
  ∃ i j, ∃ (hij : i < j) (hj : j < P.nodes.length), PumpsAt S P i j hij hj

/-- **B10.** A ray source is pumpable when some finite prefix is (the pump through `j`
uses the prefix with `j + 1` nodes, B9). -/
def RayPumpable (S : System d Label) (R : TypedRay d S.glue.interactionLaw) : Prop :=
  ∃ j, Pumpable S (R.prefixPath j)

/-- The seed state carries the seed (at a variable system). -/
theorem seedState_val (S : System d Label) : S.seedState.1 = S.seed := rfl

namespace Example

open ATAM.Paths.Example

end Example

end MRW20

end Tile



-- Prove2me | Definitions.hex_04.hex_f7.Def_Tile_MRW20_Confinement
-- name    : Tile_MRW20_Confinement
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:00:59.373487+00:00
-- url     : https://prove2.me/theorems/04f7babb-49c4-4351-96a2-3c816288e938
-- title:
--   Tile.MRW20.Confinement
-- statement:
--   MRW20 Lemma 3.1, confinement.
--
--   Definition layer of module `Tile.MRW20.Confinement` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Confinement.lean

import Definitions.hex_3c.hex_6e.Def_Tile_MRW20_SideRegion

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Arith

variable {law : Model.InteractionLaw (GluePort Label)}

end Arith

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The translate `E[P_{a..m}] + q·w` as a set of micro points `τ ∈ [4a, 4m]`. -/
def Confined (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) (b : ℕ) (q : ℕ) :
    Prop :=
  ∀ τ, 4 * b ≤ τ → τ ≤ 4 * m → (h.sideCut hst).ClosedRight (embPt P τ + shiftPt P i j q)

end Confine

section Confine2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end Confine2

end MRW20

end Tile



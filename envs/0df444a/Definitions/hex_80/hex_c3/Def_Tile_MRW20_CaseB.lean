-- Prove2me | Definitions.hex_80.hex_c3.Def_Tile_MRW20_CaseB
-- name    : Tile_MRW20_CaseB
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:03:14.719502+00:00
-- url     : https://prove2.me/theorems/80c3fa81-3bee-4832-99bd-699e8d4cd982
-- title:
--   Tile.MRW20.CaseB
-- statement:
--   MRW20 Lemma 3.1, Case B: H1′–H3′ of the extended curve.
--
--   Definition layer of module `Tile.MRW20.CaseB` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/CaseB.lean

import Definitions.hex_04.hex_f7.Def_Tile_MRW20_Confinement

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Curve

variable {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) (i j b m t : ℕ)
  (f : ℤ → Point)

end Curve

section Extremal

variable {law : Model.InteractionLaw (GluePort Label)} {P : TypedPath 2 law} {i j k u m b t m' : ℕ}

end Extremal

theorem embPt_glueMid {law : Model.InteractionLaw (GluePort Label)} (P : TypedPath 2 law) {k : ℕ}
    (hk : k + 1 < P.nodes.length) : embPt P (4 * k + 2) = glueMid P k := by
  rw [embPt_bond P hk (by norm_num : (2 : ℕ) ≤ 4)]
  simp only [glueMid, scale4Midpoint]
  rcases segPt_cases (pathPos_adjacent P hk) with ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ | ⟨e0, e1, eq⟩ |
      ⟨e0, e1, eq⟩ <;> rw [eq] <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> push_cast <;> omega

section Side

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end Side

section NoExit

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end NoExit

section CaseB

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end CaseB

end MRW20

end Tile



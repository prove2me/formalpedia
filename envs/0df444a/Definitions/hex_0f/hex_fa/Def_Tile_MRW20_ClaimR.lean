-- Prove2me | Definitions.hex_0f.hex_fa.Def_Tile_MRW20_ClaimR
-- name    : Tile_MRW20_ClaimR
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:03:47.425888+00:00
-- url     : https://prove2.me/theorems/0ffacc00-8fe5-479c-937b-7c3e239bf71f
-- title:
--   Tile.MRW20.ClaimR
-- statement:
--   MRW20 Lemma 3.1, Claim R, branch R3.
--
--   Definition layer of module `Tile.MRW20.ClaimR` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/ClaimR.lean

import Definitions.hex_80.hex_c3.Def_Tile_MRW20_CaseB
import Definitions.hex_04.hex_f7.Def_Tile_MRW20_Confinement
import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Definitions.hex_80.hex_0d.Def_Tile_ATAM_Paths_PumpCertificate
import Mathlib.Tactic.Linarith

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

/-- No translate `P_b + q·P_iP_j` is a position of `M = P_{i+1..k}`. -/
def NoContactFrom (P : TypedPath 2 law) (i j k b q : ℕ) : Prop :=
  ∀ d, i + 1 ≤ d → d ≤ k → pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) ≠ pathPos P d

/-- **Row 36j, Lemma A's condition L** (F4-2 §1.3; X4-1 §3): `P_b + w ∉ M` for `m < b < v`. -/
def NoIntermediateContact (P : TypedPath 2 law) (i j k m v : ℕ) : Prop :=
  ∀ b, m < b → b < v → NoContactFrom P i j k b 1

/-- **Row 36j, Claim R's Ẽ1** (F4-2 §1.5): `P_b + q·w ∉ M` for `m < b ≤ v` and every `q ≥ 2`. -/
def NoHigherContact (P : TypedPath 2 law) (i j k m v : ℕ) : Prop :=
  ∀ b, m < b → b ≤ v → ∀ q, 2 ≤ q → NoContactFrom P i j k b q

end Defs

section R3

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The translate `E[P_{u..v}] + q·w` lies in `H_n`. -/
def ConfinedA (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) (q : ℕ) : Prop :=
  ∀ τ, 4 * u ≤ τ → τ ≤ 4 * v → (h.sideCut hst).ClosedRight (embPt P τ + shiftPt P i j q)

end R3

end MRW20

end Tile



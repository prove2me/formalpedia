-- Prove2me | Definitions.hex_7b.hex_2a.Def_Tile_MRW20_ResetClaimR
-- name    : Tile_MRW20_ResetClaimR
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:12:45.0222+00:00
-- url     : https://prove2.me/theorems/7b2af5c3-3aaa-464c-91d6-4fb9a9099340
-- title:
--   Tile.MRW20.ResetClaimR
-- statement:
--   MRW20 Lemma 3.1: Claim R continued (`ClaimRContinue`).
--
--   Definition layer of module `Tile.MRW20.ResetClaimR` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/ResetClaimR.lean

import Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
import Definitions.hex_b5.hex_fc.Def_Tile_MRW20_Init

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {law : Model.InteractionLaw (GluePort Label)}

/-- No source `P_b`, `c < b ≤ v`, has a contact `P_b + q·P_iP_j ∈ P_{i+1..k}` with `q ≥ 1`. -/
def BlockNoContact (P : TypedPath 2 law) (i j k c v : ℕ) : Prop :=
  ∀ b q d : ℕ, c < b → b ≤ v → 1 ≤ q → i + 1 ≤ d → d ≤ k →
    pathPos P b + (q : ℤ) • (pathPos P j - pathPos P i) ≠ pathPos P d

end Defs

section Extremal2

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Extremal2

section Confine

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The translate `E[P_{c..v}] + q·w` lies in `H_n`. -/
def ConfinedB (h : IsShield S P i j k) (hst : OrdinaryState h m₀ u m v s a f) (c q : ℕ) : Prop :=
  ∀ τ, 4 * c ≤ τ → τ ≤ 4 * v → (h.sideCut hst).ClosedRight (embPt P τ + shiftPt P i j q)

end Confine

section Second

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m v s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end Second

section Reset2

open Tile.MRW20.Route Tile.MRW20.TwoWay Tile.MRW20.Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

end Reset2

variable (Label) in
/-- **Row 36j, the two geometric parts in route-explicit form** (Q4533 §1, §3, §7-F3): for every
seed-anchored `P` in prefix normal form with `j < k`, row 33 (`TranslatedRouteInD h`) and the
typed common route give `ResetDichotomy` and `ClaimRContinue` for every dominant index.  No
`¬FragilePath` premise. -/
def ResetPartsFullStatement : Prop :=
  ∀ (S : System 2 Label), S.TemperatureOne → ∀ (parent : Node 2 (GluePort Label))
    (P : TypedPath 2 S.glue.interactionLaw), SeedAnchored S parent P →
    ∀ i j k (h : IsShield S P i j k), P.nodes.length = k + 2 → j < k →
      Route.TranslatedRouteInD h → CommonRoute h → ∀ m₀, IsDominant P i j k m₀ →
        ResetDichotomy h m₀ ∧ ClaimRContinue h m₀

end MRW20

end Tile



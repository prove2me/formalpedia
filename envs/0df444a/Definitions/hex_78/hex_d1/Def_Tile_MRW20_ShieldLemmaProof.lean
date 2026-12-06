-- Prove2me | Definitions.hex_78.hex_d1.Def_Tile_MRW20_ShieldLemmaProof
-- name    : Tile_MRW20_ShieldLemmaProof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:10:02.761243+00:00
-- url     : https://prove2.me/theorems/78d1e550-543e-40fb-b1f2-4891c5c537b1
-- title:
--   Tile.MRW20.ShieldLemmaProof
-- statement:
--   MRW20 Lemma 3.1: the macro step and the assembly.
--
--   Definition layer of module `Tile.MRW20.ShieldLemmaProof` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/ShieldLemmaProof.lean

import Definitions.hex_08.hex_bc.Def_Tile_MRW20_Special
import Definitions.hex_0f.hex_fa.Def_Tile_MRW20_ClaimR
import Definitions.hex_63.hex_87.Def_Tile_MRW20_Sides

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Step

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

/-- **Row 36j, the reset after Case B** (mrw. 2246–2360; Q4492 §1.2–§1.7, Q4499 §3).  For an
ordinary state whose extremal contact `(b, t, m')` has `m < m'` (Case B; by row 36i the
translated curve is then H1–H3 at `m'`, `IsShield.caseB_partialState`), and `P` not fragile:
`P` pumps with vector `P_iP_j`, or there is an ordinary state with middle index `> m`, or a
special state.  This is the open part of row 36j; `IsShield.claimR_pump` (ClaimR.lean) is its
branch R3. -/
def CaseBReset (h : IsShield S P i j k) (m₀ : ℕ) : Prop :=
  ∀ u m v s : ℕ, ∀ a : ℤ, ∀ f : ℤ → Point, ∀ b t m' : ℕ,
    OrdinaryState h m₀ u m v s a f → ExtremalContact P i j k u m b t m' → m < m' →
      PumpsWithVector S P i j ∨
        (∃ u' m'' v' s' : ℕ, ∃ a' : ℤ, ∃ f' : ℤ → Point,
          m < m'' ∧ OrdinaryState h m₀ u' m'' v' s' a' f') ∨
        ∃ u' m'' s' : ℕ, ∃ a' : ℤ, ∃ f' : ℤ → Point, SpecialState h m₀ u' m'' s' a' f'

end Step

end MRW20

end Tile



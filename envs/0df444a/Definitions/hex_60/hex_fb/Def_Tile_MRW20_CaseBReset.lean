-- Prove2me | Definitions.hex_60.hex_fb.Def_Tile_MRW20_CaseBReset
-- name    : Tile_MRW20_CaseBReset
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:10:53.458825+00:00
-- url     : https://prove2.me/theorems/60fbe5e1-87dc-4ef6-8f2e-796fb20e92ac
-- title:
--   Tile.MRW20.CaseBReset
-- statement:
--   MRW20 Lemma 3.1: the Case-B reset from its two geometric parts.
--
--   Definition layer of module `Tile.MRW20.CaseBReset` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/CaseBReset.lean

import Definitions.hex_78.hex_d1.Def_Tile_MRW20_ShieldLemmaProof
import Definitions.hex_9f.hex_05.Def_Tile_MRW20_ResetCut
import Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Defs

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36j, piece 3 — the typed common route** (Q4492 §1.5; row 34, no-conflict branch). -/
def CommonRoute (h : IsShield S P i j k) : Prop :=
  ∃ R : TypedWord 2 (GluePort Label), TypedWord.positions R = Route.cutRoute h ∧
    (∀ n ∈ R, ∀ r, i + 1 ≤ r → r ≤ k → n.1 = pathPos P r → n.2 = (pathNode P r).2) ∧
    (∀ n ∈ R, ∀ r, j + 1 ≤ r → r ≤ k → n.1 = pathPos P r - (pathPos P j - pathPos P i) →
      n.2 = (pathNode P r).2) ∧
    (∃ (parent : Node 2 (GluePort Label)) (W : TypedPath 2 S.glue.interactionLaw),
      SeedAnchored S parent W ∧ W.nodes = P.nodes.take (i + 1) ++ R) ∧
    ∃ (parent : Node 2 (GluePort Label)) (W : TypedPath 2 S.glue.interactionLaw),
      SeedAnchored S parent W ∧
        W.nodes = P.nodes.take (j + 1) ++ TypedWord.translate (pathPos P j - pathPos P i) R

/-- **Row 36j, Lemma A dichotomy** (Q4492 §4 `caseB_direct_or_claimR`, §1.7 steps 1–5). -/
def ResetDichotomy (h : IsShield S P i j k) (m₀ : ℕ) : Prop :=
  ∀ u m v s : ℕ, ∀ a : ℤ, ∀ f : ℤ → Point, ∀ b t m' : ℕ,
    OrdinaryState h m₀ u m v s a f → ExtremalContact P i j k u m b t m' → m < m' →
      PumpsWithVector S P i j ∨
        (∃ u' v', OrdinaryState h m₀ u' m' v' (s + t) (caseBCutoff b m a)
          (caseBCurve P i j b m t f)) ∨
        (∃ u', SpecialState h m₀ u' m' (s + t) (caseBCutoff b m a) (caseBCurve P i j b m t f)) ∨
        (b = u ∧ t = 1 ∧ m' = v ∧ m < v ∧ NoIntermediateContact P i j k m v)

/-- **Row 36j, Claim R continued** (Q4492 §1.4, §1.6: R4–R9).  Claim-R pattern with `¬Ẽ1`. -/
def ClaimRContinue (h : IsShield S P i j k) (m₀ : ℕ) : Prop :=
  ∀ u m v s : ℕ, ∀ a : ℤ, ∀ f : ℤ → Point,
    OrdinaryState h m₀ u m v s a f → ExtremalContact P i j k u m u 1 v → m < v →
      NoIntermediateContact P i j k m v → ¬NoHigherContact P i j k m v →
      PumpsWithVector S P i j ∨
        (∃ u₂ m₂ v₂ s₂ : ℕ, ∃ a₂ : ℤ, ∃ f₂ : ℤ → Point,
          v < m₂ ∧ OrdinaryState h m₀ u₂ m₂ v₂ s₂ a₂ f₂) ∨
        ∃ u₂ m₂ s₂ : ℕ, ∃ a₂ : ℤ, ∃ f₂ : ℤ → Point, SpecialState h m₀ u₂ m₂ s₂ a₂ f₂

end Defs

section Assemble

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

end Assemble

end MRW20

end Tile



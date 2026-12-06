-- Prove2me | Definitions.hex_6c.hex_fd.Def_Tile_ATAM_LocalConsistency
-- name    : Tile_ATAM_LocalConsistency
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:15:02.238044+00:00
-- url     : https://prove2.me/theorems/6cfd9dcb-e314-4b64-881d-4e9e201e2418
-- title:
--   Tile.ATAM.LocalConsistency
-- statement:
--   Local consistency.
--
--   Definition layer of module `Tile.ATAM.LocalConsistency` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/LocalConsistency.lean

import Definitions.hex_24.hex_7b.Def_Tile_ATAM_Terminal

namespace Tile

namespace ATAM

/-- Every pair of occupied face-neighbors exposes equal standard glue ports.
This is stronger and cleaner than merely saying that unequal positive glues
do not contribute a bond: local consistency forbids the unequal contact. -/
def NoGlueMismatches {d : ℕ} {Label : Type*}
    (assembly : RawAssembly d (GluePort Label)) : Prop :=
  ∀ p direction first second,
    assembly p = some first →
      assembly (Geometry.Position.translate direction.step p) = some second →
        first direction = second direction.opposite

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every enabled attachment from a producible state has no excess initial
binding strength. -/
def ExactThresholdGrowth (S : System d Label) : Prop :=
  ∀ state, S.Producible state → ∀ p tile,
    S.CanAttach state p tile →
      attachmentStrength S.glue.interactionLaw state.1 p tile = S.temperature

/-- No finite or omega producible assembly contains a standard-glue
mismatch. -/
def ProduciblyMismatchFree (S : System d Label) : Prop :=
  ∀ state, S.Producible state → NoGlueMismatches state.1

/-- The natural temperature-parametric form of the class cited by Meunier et
al.; the cited construction specializes it to temperature two. -/
def LocallyConsistent (S : System d Label) : Prop :=
  S.ExactThresholdGrowth ∧ S.ProduciblyMismatchFree

end System

end ATAM

end Tile



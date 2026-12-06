-- Prove2me | Definitions.hex_b8.hex_86.Def_Tile_Blocks_Clean_part2
-- name    : Tile_Blocks_Clean_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:39:46.138972+00:00
-- url     : https://prove2.me/theorems/b886f3bf-b8e2-4a06-8340-7b030a49dba0
-- title:
--   Tile.Blocks.Clean (part 2)
-- statement:
--   Clean macroblock support and face-neighbor fuzz.
--
--   Part 2 of the definition layer of module `Tile.Blocks.Clean` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Blocks/Clean.lean

import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean
import Definitions.hex_7d.hex_eb.Def_Tile_Blocks_Representation_part2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Tile

namespace Blocks

namespace WithinOneFace

end WithinOneFace

/-- Configuration extension can only add occupied macroblocks. -/
theorem OccupiedBlock.mono
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    {small large : Configuration (Geometry.Position simulatorDim) simulatorTile}
    (hsub : Configuration.IsSubconfiguration small large)
    {p : Geometry.Position simulatorDim}
    (hoccupied : OccupiedBlock scale small p) :
    OccupiedBlock scale large p := by
  rcases hoccupied with ⟨offset, hoffset⟩
  exact ⟨offset, (extract_mono scale hsub p).support_mono hoffset⟩

/-- A macroblock is occupied in an immutable omega union exactly when it is
already occupied at some finite stage. -/
theorem occupiedBlock_limit_iff
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) :
    OccupiedBlock scale chain.limit p ↔
      ∃ n, OccupiedBlock scale (chain.state n) p := by
  constructor
  · rintro ⟨offset, hoffset⟩
    change chain.limit (cellOf scale p offset) ≠ none at hoffset
    cases hlimit : chain.limit (cellOf scale p offset) with
    | none => exact (hoffset hlimit).elim
    | some tile =>
        rcases (chain.limit_eq_some_iff (cellOf scale p offset) tile).mp
            hlimit with ⟨n, hn⟩
        refine ⟨n, offset, ?_⟩
        change chain.state n (cellOf scale p offset) ≠ none
        simp [hn]
  · rintro ⟨n, hn⟩
    exact hn.mono (chain.stage_le_limit n)

/-- Clean mapping is closed under immutable omega unions when each finite
stage is clean relative to its own represented image.  A non-origin block
born at one finite stage rules out the exceptional origin-only branch at all
later common stages; the regular represented witness then persists to the
limit. -/
theorem Representation.mapsCleanly_limit
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (chain : Configuration.OmegaChain
      (Geometry.Position simulatorDim) simulatorTile)
    (hclean : ∀ n, R.MapsCleanly slice (chain.state n)) :
    R.MapsCleanly slice chain.limit := by
  classical
  by_cases horigin : OriginPinned scale chain.limit
  · exact Or.inl horigin
  · apply Or.inr
    have hnonorigin : ∃ r,
        OccupiedBlock scale chain.limit r ∧
          r ≠ Geometry.Position.origin := by
      by_contra hnone
      apply horigin
      intro r hr
      by_contra hrne
      exact hnone ⟨r, hr, hrne⟩
    rcases hnonorigin with ⟨r, hr, hrne⟩
    rcases (occupiedBlock_limit_iff chain r).mp hr with ⟨nr, hrNr⟩
    intro p hp
    rcases (occupiedBlock_limit_iff chain p).mp hp with ⟨np, hpNp⟩
    let k := max nr np
    have hrK : OccupiedBlock scale (chain.state k) r :=
      hrNr.mono (chain.mono (Nat.le_max_left nr np))
    have hpK : OccupiedBlock scale (chain.state k) p :=
      hpNp.mono (chain.mono (Nat.le_max_right nr np))
    rcases hclean k with hkOrigin | hkRegular
    · exact (hrne (hkOrigin r hrK)).elim
    · rcases hkRegular p hpK with ⟨q, hq, hface⟩
      refine ⟨q, ?_, hface⟩
      exact (R.represented_mono slice (chain.stage_le_limit k)).support_mono hq

end Blocks

end Tile



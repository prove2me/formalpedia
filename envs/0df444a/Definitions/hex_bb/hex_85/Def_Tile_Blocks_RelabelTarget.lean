-- Prove2me | Definitions.hex_bb.hex_85.Def_Tile_Blocks_RelabelTarget
-- name    : Tile_Blocks_RelabelTarget
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:07:46.324126+00:00
-- url     : https://prove2.me/theorems/bb85aaa5-43ae-4a66-853b-385adf82bf18
-- title:
--   Tile.Blocks.RelabelTarget
-- statement:
--   Target-side transport of block representations.
--
--   Definition layer of module `Tile.Blocks.RelabelTarget` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Blocks/RelabelTarget.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean

namespace Tile

namespace Blocks

variable {simulatorDim targetDim : ℕ} {scale : ℕ+}
  {simulatorTile targetTileA targetTileB : Type*}

namespace Representation

/-- Checked target-output transport of a block representation.  The decoder
becomes `Option.bind` of the old decoder: undefined blocks stay undefined,
and outputs sanitized by `f` become undefined.  Validity is preserved for an
arbitrary `f`: if the transported decode of a small content is defined, the
old decode was defined with an unsanitized output, the old validity carries
that exact output to every extension, and `f` treats it identically there. -/
def relabelTarget
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB) :
    Representation simulatorDim targetDim scale simulatorTile targetTileB where
  decode content := (R.decode content).bind f
  valid := by
    intro small large target hsub hdecode
    cases hsmall : R.decode small with
    | none => rw [hsmall] at hdecode; exact absurd hdecode (by simp)
    | some tileA =>
        rw [hsmall] at hdecode
        rw [R.valid hsub hsmall]
        exact hdecode

@[simp]
theorem relabelTarget_decode
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (content : Content simulatorDim scale simulatorTile) :
    (R.relabelTarget f).decode content = (R.decode content).bind f := rfl

/-- The transported represented configuration, cell by cell.  This is the
raw equation with no legality hypothesis. -/
@[simp]
theorem relabelTarget_represented_apply
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (q : Geometry.Position targetDim) :
    (R.relabelTarget f).represented slice simulator q =
      (R.represented slice simulator q).bind f := rfl

/-- The transported represented configuration as a function.  Raw form,
before any inventory hypothesis. -/
theorem relabelTarget_represented
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    (f : targetTileA → Option targetTileB)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile) :
    (R.relabelTarget f).represented slice simulator =
      fun q => (R.represented slice simulator q).bind f := rfl

/-- On the legal boundary the transport is a total payload map: if the old
representation ranges in an inventory on which `f` never sanitizes — it
agrees with a total map `g` there — then the transported represented
configuration is exactly the `g`-mapped one.  This is the equation consumed
by the simulation-clause transports.  The range hypothesis is the
`Blocks.Representation.RangeIn` predicate spelled out; this Blocks-generic
module deliberately does not import the Simulation layer that names it. -/
theorem relabelTarget_represented_map
    (R : Representation simulatorDim targetDim scale simulatorTile targetTileA)
    {f : targetTileA → Option targetTileB} {g : targetTileA → targetTileB}
    {inventory : Finset targetTileA}
    (hrange : ∀ content tile, R.decode content = some tile →
      tile ∈ inventory)
    (hf : ∀ tile ∈ inventory, f tile = some (g tile))
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator :
      Configuration (Geometry.Position simulatorDim) simulatorTile) :
    (R.relabelTarget f).represented slice simulator =
      fun q => (R.represented slice simulator q).map g := by
  funext q
  rw [relabelTarget_represented_apply]
  cases hdecode : R.represented slice simulator q with
  | none => rfl
  | some tileA =>
      have hmem : tileA ∈ inventory := hrange _ tileA hdecode
      simp [hf tileA hmem]

end Representation

/-- Clean mapping sees the represented target only through its occupied
support, so it transports across any support-preserving change of the target
payload — in particular across checked relabeling on the legal boundary. -/
theorem MapsCleanlyTo.of_support_eq
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {targetA : Configuration (Geometry.Position targetDim) targetTileA}
    {targetB : Configuration (Geometry.Position targetDim) targetTileB}
    (hclean : MapsCleanlyTo scale slice simulator targetA)
    (hsupport : targetB.support = targetA.support) :
    MapsCleanlyTo scale slice simulator targetB := by
  rcases hclean with horigin | hregular
  · exact Or.inl horigin
  · refine Or.inr fun p hp => ?_
    rcases hregular p hp with ⟨q, hq, hface⟩
    refine ⟨q, ?_, hface⟩
    rw [hsupport]
    exact hq

end Blocks

end Tile



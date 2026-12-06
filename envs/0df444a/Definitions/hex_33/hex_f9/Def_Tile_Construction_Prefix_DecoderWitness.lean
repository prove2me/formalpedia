-- Prove2me | Definitions.hex_33.hex_f9.Def_Tile_Construction_Prefix_DecoderWitness
-- name    : Tile_Construction_Prefix_DecoderWitness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:46:23.967915+00:00
-- url     : https://prove2.me/theorems/33f9bbbc-667d-42cb-9db3-333a5956c70a
-- title:
--   Tile.Construction.Prefix.DecoderWitness
-- statement:
--   Exact TakePrime witnesses and finite earlier Commit dependencies, M3 §1 and §4.3. -/.
--
--   Definition layer of module `Tile.Construction.Prefix.DecoderWitness` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/DecoderWitness.lean

import Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp

set_option autoImplicit false

namespace Tile.Construction.Prefix.DecoderWitness

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Exact prime decoder witness data for M3 §1 clause 5 and §4 exact
root retention. The two branches are precisely `CommitLayout.decode_eq_some_iff`.
Every earlier PASS atom is retained, rather than only a selected semantic trace. -/
inductive ExactDecoderWitness (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (source : (simulator code hcode hseed).State)
    (block : Position 2) (targetTile : TileType 2 (GluePort code.Label)) where
  | seed (centerTile : TileType 3 (GluePort String))
      (present : (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          source.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block))
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
              some centerTile)
      (seed_eq : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
          centerTile =
        some targetTile)
  | commit (centerTile : TileType 3 (GluePort String))
      (present : (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          source.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block))
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center =
              some centerTile)
      (nonseed : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).seedOf
          centerTile = none)
      (side : Fin 4) (index : Nat)
      (side_eq : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).sideOf
          centerTile = some side)
      (bound : index < (Tile.Construction.Platform.Construction.layout code hcode hseed 0
          []).entryCount side)
      (takeTile : TileType 3 (GluePort String))
      (take_present : (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          source.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block))
          ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station side
              index) = some takeTile)
      (take_class : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsTake
          side index takeTile)
      (passTiles : Fin index → TileType 3 (GluePort String))
      (pass_present : ∀ j : Fin index,
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) source.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block))
            ((Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station side
                j.val) =
              some (passTiles j))
      (pass_class : ∀ j : Fin index,
        (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).IsPass side j.val
            (passTiles j))
      (entry_eq : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry side
          index
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) source.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block)) = some targetTile)

namespace ExactDecoderWitness

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
  {block : Position 2} {targetTile : TileType 2 (GluePort code.Label)}

/-- All and only the positive cell atoms of the chosen exact witness.
The positional entry is fixed data and introduces no additional cell atom. -/
def cells (w : ExactDecoderWitness code hcode hseed source block targetTile) :
    Finset (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)) :=
  match w with
  | .seed _ _ _ => {(Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center}
  | .commit _ _ _ side index _ _ _ _ _ _ _ _ _ =>
      insert (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center
        (((Finset.range (index+1)).image fun j =>
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).station side j))

/-- The exact witness implies its fixed prime layout's decode, without an
ancestry, completion, or scheduling premise. -/
theorem decode (w : ExactDecoderWitness code hcode hseed source block targetTile) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) source.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block)) = some targetTile := by
  cases w with
  | seed centerTile present seed_eq =>
    exact Tile.Construction.Native.CommitDecoder.CommitLayout.decode_seed _ present seed_eq
  | commit centerTile present nonseed side index side_eq bound takeTile take_present
      take_class passTiles pass_present pass_class entry_eq =>
    apply Tile.Construction.Native.CommitDecoder.CommitLayout.decode_commit _ present nonseed
        side_eq _ entry_eq
    refine ⟨bound,⟨takeTile,take_present,take_class⟩,?_⟩
    intro j hj
    exact ⟨passTiles ⟨j,hj⟩,pass_present ⟨j,hj⟩,pass_class ⟨j,hj⟩⟩

/-- Every actual prime decode admits exact centre/TAKE/PASS witness data.
The quantifier ranges over the full content, including noncanonical aliases. -/
theorem nonempty_of_decode
    (h : (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) source.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block)) = some targetTile) :
    Nonempty (ExactDecoderWitness code hcode hseed source block targetTile) := by
  obtain ⟨centerTile,present,hbranch⟩ :=
    (Tile.Construction.Native.CommitDecoder.CommitLayout.decode_eq_some_iff _ _ _).mp h
  rcases hbranch with hseed | ⟨nonseed,side,index,side_eq,hcommit,entry_eq⟩
  · exact ⟨.seed centerTile present hseed⟩
  · obtain ⟨bound,⟨takeTile,take_present,take_class⟩,hpass⟩ := hcommit
    let passTiles : Fin index → TileType 3 (GluePort String) :=
      fun j => Classical.choose (hpass j.val j.isLt)
    have pass_present := fun j : Fin index => (Classical.choose_spec (hpass j.val j.isLt)).1
    have pass_class := fun j : Fin index => (Classical.choose_spec (hpass j.val j.isLt)).2
    exact ⟨.commit centerTile present nonseed side index side_eq bound takeTile
      take_present take_class passTiles pass_present pass_class entry_eq⟩

/-- A noninitial history occurrence used at one of this exact witness's
physical cells. The future ownership clause quantifies over EVERY witness w. -/
def UsesOccurrence (w : ExactDecoderWitness code hcode hseed source block targetTile)
    (history : SourceHistory code hcode hseed source) (o : history.NonseedOccurrence) : Prop :=
  ∃ cell ∈ w.cells, (history.placement o).position =
    Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed block) cell

end ExactDecoderWitness

/-- An already represented parent means an exact prime witness in the
actual finite past of this birth. It is a decoration produced by the joint
sender theorem, and is deliberately absent from raw structural records.
M3 §1 clause 4 and §4.1's chronological sender induction. -/
structure EarlierCommit {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (owner : Position 2) where
  past : history.FinitePast child
  targetTile : TileType 2 (GluePort code.Label)
  witness : ExactDecoderWitness code hcode hseed past.state owner targetTile

/-- Fixed finite witness-cell membership. The named barrier keeps record
elaboration from unfolding the concrete native program through the witness
indices; its proposition is exactly membership in the decoder's finite set. -/
@[irreducible] def ExactDecoderWitness.ContainsCell
    {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
    {block : Position 2} {targetTile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source block targetTile)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)) : Prop :=
  cell ∈ witness.cells

/-- The exact raw finite Commit past, with its concrete native State
conversion performed once outside dependent record-field inference. -/
@[irreducible] def EarlierCommit.raw {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {owner : Position 2} (commit : EarlierCommit history child owner) :
    RawAssembly 3 (GluePort String) := commit.past.state.1

/-- Exact full-function lookup, independent of a concrete native system. -/
@[irreducible] def FullAtomAt (assembly : RawAssembly 3 (GluePort String))
    (position : Position 3) (tile : TileType 3 (GluePort String)) : Prop :=
  assembly position = some tile

/-- A finite dependency record over abstract atom/cell data. Keeping this
structure generic prevents its generated recursor from expanding a concrete
native simulator. The installed specialization below supplies every argument. -/
structure FiniteAtomDependencies (Cell Atom : Type*) (contains : Cell → Prop)
    (atomPosition : Atom → Position 3) (atomTile : Atom → TileType 3 (GluePort String))
    (cellPosition : Cell → Position 3) (assembly : RawAssembly 3 (GluePort String)) where
  atom : ∀ (cell : Cell), contains cell → Atom
  position_eq : ∀ (cell : Cell) (member : contains cell),
    atomPosition (atom cell member) = cellPosition cell
  tile_eq : ∀ (cell : Cell) (member : contains cell),
    FullAtomAt assembly (atomPosition (atom cell member)) (atomTile (atom cell member))

/-- The exact fixed-history specialization: every centre/TAKE/PASS witness
cell retains its earlier full physical atom and its lookup in the actual
finite Commit past. There is no abstract validity predicate in this type.
M3 §4.3's finite Commit dependencies. -/
@[irreducible] def CommitDependencies {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {owner : Position 2} (commit : EarlierCommit history child owner) : Type :=
  FiniteAtomDependencies (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale
      code.tiles.length))
    (history.EarlierAtom child) commit.witness.ContainsCell
    (fun atom : history.EarlierAtom child => atom.position)
    (fun atom : history.EarlierAtom child => atom.tile)
    (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed owner)) commit.raw

/-- An earlier represented value with its finite, actual same-history
witness references. It does not assert a decode for the current receiver.
M3 §1 clause 4 and §4.1's chronological sender induction. -/
structure DecoratedCommit {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) (owner : Position 2) where
  commit : EarlierCommit history child owner
  dependencies : CommitDependencies commit

/-- The chosen same-owner or represented-parent decoration is retained
as certificate data, including the particular finite Commit atom references.
Existence of an unrelated new witness is not extension of this record. -/
inductive ParentDecoration {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) (child : history.NonseedOccurrence)
    (parentOwner childOwner : Position 2) where
  | same (equal : parentOwner = childOwner)
  | represented (witness : DecoratedCommit history child parentOwner)

/-- The seed branch of an exact witness is backed by the literal native
seed centre at that same physical site, rather than by a later alias with
a nonempty `seedOf` value. Nonseed Commit witnesses use the other clause. -/
def ExactDecoderWitness.NativeSeed {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} {source : (simulator code hcode hseed).State}
    {block : Position 2} {targetTile : TileType 2 (GluePort code.Label)}
    (witness : ExactDecoderWitness code hcode hseed source block targetTile) : Prop :=
  match witness with
  | .seed tile _ _ =>
      (simulator code hcode hseed).seed
        (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          (Tile.Construction.Encoding.GridLayout.slice.embed block)
          (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).center) = some tile
  | .commit .. => True

end

end Tile.Construction.Prefix.DecoderWitness



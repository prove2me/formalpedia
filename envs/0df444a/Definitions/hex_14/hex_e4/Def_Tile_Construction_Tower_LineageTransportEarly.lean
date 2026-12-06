-- Prove2me | Definitions.hex_14.hex_e4.Def_Tile_Construction_Tower_LineageTransportEarly
-- name    : Tile_Construction_Tower_LineageTransportEarly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:39:26.410967+00:00
-- url     : https://prove2.me/theorems/14e43a64-c5e7-5739-b560-51d28e6a6f23
-- title:
--   Tile.Construction.Tower.LineageTransport early part
-- statement:
--   Algebra for the existing chosen-record inclusions of M3 §5.
--
--   Definition layer of module `Tile.Construction.Tower.LineageTransport` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the declarations of the module that the proofs of its theorem nodes use, placed before the first declaration that needs a theorem node, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/LineageTransport.lean

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0

set_option autoImplicit false

namespace Tile.Construction.Tower.LineageTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem receiverContext_id (context : ReceiverContext code) :
    SourceTransport.receiverContext id context = context := by
  cases context
  simp only [SourceTransport.receiverContext,WordVersion.reindex_id,EntryRef.reindex_id]

theorem selecting_id (role : SelectStationRole) (choice : Option EntryRef) :
    SourceTransport.Selecting id role role choice choice := by
  unfold SourceTransport.Selecting
  refine ⟨(WordVersion.reindex_id role.word).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases choice <;> simp only [EntryRef.reindex_id,and_self]

theorem returning_id (role : SelectReturnRole) :
    SourceTransport.Returning id role role := by
  unfold SourceTransport.Returning
  exact ⟨(WordVersion.reindex_id role.word).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Physical lookup transport composes without any monotonicity assumption
on unrelated old birth ranks. -/
def historyIdentity {finish : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish) : history.Embedding history where
  rankMap := id
  lookup_preserved := by intro n position tile bound; exact bound

def historyComposition {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    (leading : before.Embedding intermediate) (trailing : intermediate.Embedding after) :
    before.Embedding after where
  rankMap := trailing.rankMap ∘ leading.rankMap
  lookup_preserved := by
    intro n position tile bound
    exact trailing.lookup_preserved (leading.rankMap n) position tile
      (leading.lookup_preserved n position tile bound)

theorem atom_id {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    (atom : history.EarlierAtom child) : CertificateTransport.Atom id atom atom := by
  exact ⟨(EntryRef.reindex_id atom.ref).symm,rfl,rfl⟩

theorem atom_comp {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
    {c : after.NonseedOccurrence}
    {oldAtom : before.EarlierAtom a} {midAtom : intermediate.EarlierAtom b}
    {newAtom : after.EarlierAtom c} (f g : Nat → Nat)
    (leading : CertificateTransport.Atom f oldAtom midAtom)
    (trailing : CertificateTransport.Atom g midAtom newAtom) :
    CertificateTransport.Atom (g ∘ f) oldAtom newAtom := by
  obtain ⟨refA,posA,tileA⟩ := leading
  obtain ⟨refB,posB,tileB⟩ := trailing
  refine ⟨?_,posB.trans posA,tileB.trans tileA⟩
  calc
    newAtom.ref = midAtom.ref.reindex g := refB
    _ = (oldAtom.ref.reindex f).reindex g := congrArg (EntryRef.reindex g) refA
    _ = oldAtom.ref.reindex (g ∘ f) := (EntryRef.reindex_comp f g oldAtom.ref).symm

theorem commit_id {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {owner : Position 2} (commit : DecoratedCommit history child owner) :
    CertificateTransport.Commit id commit commit := by
  unfold CertificateTransport.Commit
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro cell oldMember newMember
  exact atom_id (commitAtom commit cell oldMember)

theorem commit_comp {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
    {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}
    {oldCommit : DecoratedCommit before a ownerA}
    {midCommit : DecoratedCommit intermediate b ownerB}
    {newCommit : DecoratedCommit after c ownerC} (f g : Nat → Nat)
    (leading : CertificateTransport.Commit f oldCommit midCommit)
    (trailing : CertificateTransport.Commit g midCommit newCommit) :
    CertificateTransport.Commit (g ∘ f) oldCommit newCommit := by
  unfold CertificateTransport.Commit at leading trailing ⊢
  obtain ⟨ownerEqA,tileA,selectionA,cellsA,atomsA⟩ := leading
  obtain ⟨ownerEqB,tileB,selectionB,cellsB,atomsB⟩ := trailing
  refine ⟨ownerEqB.trans ownerEqA,tileB.trans tileA,selectionB.trans selectionA,
    cellsB.trans cellsA,?_⟩
  intro cell oldMember newMember
  have middleMember : midCommit.commit.witness.ContainsCell cell := by
    simpa only [ExactDecoderWitness.ContainsCell,cellsA] using oldMember
  exact atom_comp f g (atomsA cell oldMember middleMember) (atomsB cell middleMember newMember)

theorem decoration_id {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {parentOwner childOwner : Position 2}
    (decoration : ParentDecoration history child parentOwner childOwner) :
    CertificateTransport.Decoration id decoration decoration := by
  unfold CertificateTransport.Decoration
  refine ⟨rfl,rfl,?_⟩
  cases decoration with
  | same equal => trivial
  | represented commit => exact commit_id commit

theorem decoration_comp {first middle last : (simulator code hcode hseed).State}
    {before : SourceHistory code hcode hseed first}
    {intermediate : SourceHistory code hcode hseed middle}
    {after : SourceHistory code hcode hseed last}
    {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
    {c : after.NonseedOccurrence}
    {parentA childA parentB childB parentC childC : Position 2}
    {oldDecoration : ParentDecoration before a parentA childA}
    {midDecoration : ParentDecoration intermediate b parentB childB}
    {newDecoration : ParentDecoration after c parentC childC} (f g : Nat → Nat)
    (leading : CertificateTransport.Decoration f oldDecoration midDecoration)
    (trailing : CertificateTransport.Decoration g midDecoration newDecoration) :
    CertificateTransport.Decoration (g ∘ f) oldDecoration newDecoration := by
  unfold CertificateTransport.Decoration at leading trailing ⊢
  obtain ⟨parentEqA,childEqA,leading⟩ := leading
  obtain ⟨parentEqB,childEqB,trailing⟩ := trailing
  refine ⟨parentEqB.trans parentEqA,childEqB.trans childEqA,?_⟩
  cases oldDecoration with
  | same oldEqual =>
      cases midDecoration with
      | represented midCommit => exact False.elim leading
      | same midEqual =>
          cases newDecoration with
          | same newEqual => trivial
          | represented newCommit => exact False.elim trailing
  | represented oldCommit =>
      cases midDecoration with
      | same midEqual => exact False.elim leading
      | represented midCommit =>
          cases newDecoration with
          | same newEqual => exact False.elim trailing
          | represented newCommit => exact commit_comp f g leading trailing

/-- Identity reindexing changes no native source parameter. The cases are
only the declared source sum and the seed/birth anchor constructors. -/
theorem outgoingPiece_id (piece : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) :
    SourceTransport.outgoingPiece id piece = piece := by
  cases piece <;> (try cases_type* DelayRun) <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem dispatchPiece_id (piece : Dispatch.SourcePiece) :
    SourceTransport.dispatchPiece id piece = piece := by
  cases piece <;> cases_type* Dispatch.Root <;> cases_type* WordVersion <;>
    cases_type* EntryRef <;> rfl

theorem outgoing_id (occurrence : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) :
    SourceTransport.Outgoing id occurrence occurrence := by
  unfold SourceTransport.Outgoing
  refine ⟨(EntryRef.reindex_id occurrence.ref).symm,
    (EntryRef.reindex_id occurrence.parent).symm,rfl,rfl,
    Or.inl ⟨(outgoingPiece_id occurrence.source).symm,?_⟩⟩
  cases occurrence.choice <;> simp only [Option.map_none,Option.map_some,EntryRef.reindex_id]

theorem dispatching_id (occurrence : Dispatch.Occurrence) :
    SourceTransport.Dispatching id occurrence occurrence := by
  unfold SourceTransport.Dispatching
  refine ⟨(EntryRef.reindex_id occurrence.ref).symm,
    (EntryRef.reindex_id occurrence.parent).symm,rfl,
    Or.inl ⟨(dispatchPiece_id occurrence.source).symm,?_⟩⟩
  cases occurrence.choice <;> simp only [Option.map_none,Option.map_some,EntryRef.reindex_id]

theorem source_id (source : AuthSource code hcode hseed) :
    SourceTransport.Source id source source := by
  cases source with
  | receiver context role => exact ⟨(receiverContext_id context).symm,rfl⟩
  | selectStation role choice => exact selecting_id role choice
  | selectReturn role choice => exact ⟨returning_id role,(EntryRef.reindex_id choice).symm⟩
  | dispatch occurrence => exact dispatching_id occurrence
  | outgoing occurrence => exact outgoing_id occurrence

open Tile.Construction.Prefix.Source.SourceTransport

theorem outgoing_moves_reindex (f : Nat → Nat)
    (piece : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece) (turn : Fin 4) :
    (outgoingPiece f piece).moves turn = piece.moves turn := by
  cases piece <;> rfl

theorem dispatch_moves_reindex (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (dispatchPiece f piece).moves = piece.moves := by
  cases piece <;> rfl

/-- The pending relation observes these exact fields, with no prospective
row commitment. These tuples are proof views of the existing source sum. -/
abbrev OutView := WordVersion × Fin 4 × Bool × Nat × Nat × List Bool

abbrev DispView := Dispatch.Root × Nat × Nat × Nat × List Bool

def outViewReindex (f : Nat → Nat) (view : OutView) : OutView :=
  ⟨view.1.reindex f,view.2⟩

def dispViewReindex (f : Nat → Nat) (view : DispView) : DispView :=
  ⟨dispatchRoot f view.1,view.2⟩

def outView : Tile.Construction.Passes.Out.OutgoingSource.SourcePiece → Option OutView
  | .outStation word side odd column trace =>
      some ⟨word,side,odd,column.val,trace.state,trace.writtenPrefix⟩
  | _ => none

def dispView : Dispatch.SourcePiece → Option DispView
  | .cbpStation root phase column trace =>
      some ⟨root,phase.val,column.val,trace.state,trace.writtenPrefix⟩
  | _ => none

section RecordTransport

variable {first middle last : (simulator code hcode hseed).State}
  {before : SourceHistory code hcode hseed first}
  {intermediate : SourceHistory code hcode hseed middle}
  {after : SourceHistory code hcode hseed last}
  {rawA : RawSkeleton before} {rawB : RawSkeleton intermediate} {rawC : RawSkeleton after}
  {ancestryA : AuthenticatedAncestry rawA} {ancestryB : AuthenticatedAncestry rawB}
  {ancestryC : AuthenticatedAncestry rawC}
  {a : before.NonseedOccurrence} {b : intermediate.NonseedOccurrence}
  {c : after.NonseedOccurrence} {ownerA ownerB ownerC : Position 2}

theorem registered_id {source : AuthSource code hcode hseed}
    (registered : SourceMaterial.RegisteredEarlier ancestryA a ownerA source) :
    CertificateTransport.Registered id id registered registered := by
  exact ⟨rfl,source_id source,decoration_id registered.decoration⟩

theorem realized_id {target : SourceMaterial.Stage code} {need : SourceMaterial.Need}
    {recipe : SourceMaterial.Recipe code hcode hseed target need}
    (realized : SourceMaterial.Realized ancestryA a ownerA recipe) :
    CertificateTransport.Realized id id realized realized := by
  unfold CertificateTransport.Realized
  refine ⟨?_,?_,?_,?_⟩
  · cases writer : recipe.writer <;> simp only [source_id]
  · induction recipe.auxiliary with
    | nil => exact .nil
    | cons source rest ih => exact .cons (source_id source) ih
  · intro oldSource oldWriter newSource newWriter
    have equal : oldSource = newSource := Option.some.inj (oldWriter.symm.trans newWriter)
    subst newSource
    exact registered_id (realized.writer oldSource oldWriter)
  · intro source member
    exact ⟨source,member,registered_id (realized.auxiliary source member)⟩

theorem material_id {target : SourceMaterial.Stage code}
    (material : SourceMaterial.EntryMaterial ancestryA a target) :
    CertificateTransport.Material id id material material := by
  unfold CertificateTransport.Material
  refine ⟨rfl,rfl,?_⟩
  intro oldIndex newIndex equal
  have same : newIndex = oldIndex := Fin.ext equal
  subst newIndex
  exact realized_id (material.realized oldIndex)

end RecordTransport

/-- The identity keeps the actual history, every source presentation, and
all particular parent/material witnesses. -/
def sourceEmbeddingIdentity {finish : (simulator code hcode hseed).State}
    (certificate : SourceCertificate code hcode hseed finish) :
    SourceEmbedding certificate certificate where
  history := historyIdentity certificate.history
  occurrence := id
  rank_eq := by intro child; rfl
  node_eq := by intro child; rfl
  alias_eq := by intro child; rfl
  source := by intro child; exact source_id _
  parent := by intro child; exact atom_id _
  direction := by intro child; rfl
  parent_occurrence := by intro child parent bound; exact bound
  parent_decoration := by intro child parent oldParent newParent; exact decoration_id _
  material := by
    intro child target oldStage
    exact ⟨target,oldStage,material_id _⟩

end

end Tile.Construction.Tower.LineageTransport



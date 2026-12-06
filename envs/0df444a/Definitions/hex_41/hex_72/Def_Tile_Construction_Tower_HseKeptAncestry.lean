-- Prove2me | Definitions.hex_41.hex_72.Def_Tile_Construction_Tower_HseKeptAncestry
-- name    : Tile_Construction_Tower_HseKeptAncestry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:02:06.671638+00:00
-- url     : https://prove2.me/theorems/4172bbc4-65cb-556e-bfdf-483a55e05963
-- title:
--   Tile.Construction.Tower.HseKeptAncestry
-- statement:
--   # Relations to the X data -/.
--
--   Definition layer of module `Tile.Construction.Tower.HseKeptAncestry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/HseKeptAncestry.lean

import Definitions.hex_e3.hex_9a.Def_Tile_Construction_Tower_HseKeep
import Definitions.hex_41.hex_ff.Def_Tile_Construction_Tower_AuthEdgeReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.HseKeptAncestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.AuthEdgeReindex Tile.Construction.Tower.HseKeep

open Classical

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem dispatchPiece_root (f : Nat → Nat) (p : Dispatch.SourcePiece) :
    (SourceTransport.dispatchPiece f p).root = SourceTransport.dispatchRoot f p.root := by
  cases p <;> rfl

/-- Owner-changing cast of a parent decoration. -/
def castDecoration {Y : (simulator code hcode hseed).State}
    {hist : SourceHistory code hcode hseed Y} {y : hist.NonseedOccurrence}
    {po po' co co' : Position 2} (hp : po = po') (hc : co = co')
    (d : ParentDecoration hist y po co) : ParentDecoration hist y po' co' :=
  hp ▸ hc ▸ d

theorem decoration_cast_rel {X Y : (simulator code hcode hseed).State}
    {old : SourceHistory code hcode hseed X} {hist : SourceHistory code hcode hseed Y}
    {x : old.NonseedOccurrence} {y : hist.NonseedOccurrence} {f : ℕ → ℕ}
    {qo qc po po' co co' : Position 2} (hp : po = po') (hc : co = co')
    (d0 : ParentDecoration old x qo qc) (d : ParentDecoration hist y po co)
    (rel : CertificateTransport.Decoration f d0 d) :
    CertificateTransport.Decoration f d0 (castDecoration hp hc d) := by
  subst hp
  subst hc
  exact rel

section Kept

variable {X : (simulator code hcode hseed).State} (cX : SourceCertificate code hcode hseed X)
  (K : KeptHistory cX.history (Keep cX))

/-- The kept rank map. -/
abbrev rk : ℕ → ℕ := Nat.count (Good cX)

theorem hlook : ∀ n, Good cX n → K.hist.lookup (rk cX n) = cX.history.lookup n := by
  rintro n ⟨x,rfl,hx⟩
  have e : rk cX (cX.history.rank x) = K.hist.rank (K.occ x hx) := (K.occ_rank x hx).symm
  rw [e]
  exact K.lookup_occ hx

theorem hlt : ∀ m n, Good cX m → Good cX n → m < n → rk cX m < rk cX n := by
  intro m n hm _ h
  exact Nat.count_strict_mono hm h

theorem good_src (y : K.hist.NonseedOccurrence) : Good cX (cX.history.rank (K.src y)) :=
  ⟨K.src y,rfl,K.src_keep y⟩

theorem good_keep {x : cX.history.NonseedOccurrence} (hx : Keep cX x) :
    Good cX (cX.history.rank x) := ⟨x,rfl,hx⟩

theorem rank_src (y : K.hist.NonseedOccurrence) :
    K.hist.rank y = rk cX (cX.history.rank (K.src y)) :=
  (congrArg K.hist.rank (K.occ_src y)).symm.trans (K.occ_rank _ _)

/-- The raw parent atom of `y`, reindexed from that of `K.src y`. -/
def parentAtom (y : K.hist.NonseedOccurrence) : K.hist.EarlierAtom y :=
  atom_reindex (hlook cX K) (hlt cX) (good_src cX K y) (rank_src cX K y)
    (cX.raw.parent (K.src y)).atom (parent_good cX (K.src_keep y))

def rawH : RawSkeleton K.hist where
  sourceAlias y := ⟨(cX.raw.sourceAlias (K.src y)).val,by
    rw [(cX.raw.sourceAlias (K.src y)).property,K.placement_src]⟩
  parent y := {
    atom := parentAtom cX K y
    direction := (cX.raw.parent (K.src y)).direction
    adjacent := by
      rw [← K.placement_src y]
      exact (cX.raw.parent (K.src y)).adjacent
    positive := by
      rw [← K.placement_src y]
      exact (cX.raw.parent (K.src y)).positive }

theorem rawH_ref (y : K.hist.NonseedOccurrence) :
    ((rawH cX K).parent y).atom.ref = (cX.raw.parent (K.src y)).atom.ref.reindex (rk cX) :=
  And.left (atom_reindex_rel (hlook cX K) (hlt cX) (good_src cX K y) (rank_src cX K y)
    (cX.raw.parent (K.src y)).atom (parent_good cX (K.src_keep y)))

/-- The H registration at `y`, reindexed from that of `K.src y`. -/
def regH (y : K.hist.NonseedOccurrence) : AuthRegistration K.hist y :=
  registration_reindex (hlook cX K) (hlt cX) (good_src cX K y) (rank_src cX K y)
    (cX.ancestry.registration (K.src y)) (K.placement_src y).symm
    (choice_good cX (K.src_keep y)) (head_good cX (K.src_keep y))

theorem regH_source (y : K.hist.NonseedOccurrence) :
    (regH cX K y).source =
      AuthSource.reindex (rk cX) (cX.ancestry.registration (K.src y)).source := by
  simp only [regH, Tile.Construction.Tower.BindingReindex.registration_reindex]

theorem selectedRootH (y : K.hist.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hd : (regH cX K y).source = .dispatch d) :
    SelectedRootBinding (regH cX K) y d.source.root := by
  rw [regH_source] at hd
  rcases hs : (cX.ancestry.registration (K.src y)).source with
    ⟨context,role⟩ | ⟨role,choice⟩ | ⟨role,choice⟩ | d0 | role
  all_goals rw [hs] at hd
  all_goals try (cases hd; done)
  change AuthSource.dispatch (dispatchReindex (rk cX) d0) = .dispatch d at hd
  cases hd
  obtain ⟨sel,term,role,final,lc,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
    h18⟩ := cX.ancestry.selected_root (K.src y) d0 hs
  have hdy : Dec X d0.source.root.word.sender := by
    have hk := K.src_keep y
    unfold Keep at hk
    rw [hs] at hk
    change Dec X d0.owner at hk
    rwa [Tile.Construction.Progress.OwnerDescent.dispatch_owner_root] at hk
  have hsel : Keep cX sel := by
    change Dec X (cX.ancestry.registration sel).source.owner
    rw [h4]
    change Dec X role.word.sender
    rw [h12]
    exact hdy
  have hterm : Keep cX term := by
    change Dec X (cX.ancestry.registration term).source.owner
    rw [h5]
    change Dec X final.word.sender
    rw [← h7,h12]
    exact hdy
  change SelectedRootBinding (regH cX K) y (SourceTransport.dispatchPiece (rk cX) d0.source).root
  rw [dispatchPiece_root]
  refine ⟨K.occ sel hsel,K.occ term hterm,SelectStationRole.reindex (rk cX) role,
    SelectReturnRole.reindex (rk cX) final,lc.reindex (rk cX),?_,?_,?_,?_,?_,h6,?_,h8,h9,h10,h11,
    h12,h13,h14,h15,h16,h17,h18⟩
  · change d0.source.root.selected.reindex (rk cX) = _
    rw [h1,K.occ_rank]
    rfl
  · change K.hist.Earlier (d0.source.root.selected.reindex (rk cX)) y
    rw [h1] at h2 ⊢
    change cX.history.rank sel < cX.history.rank (K.src y) at h2
    change rk cX (cX.history.rank sel) < K.hist.rank y
    rw [rank_src cX K y]
    exact hlt cX _ _ (good_keep cX hsel) (good_src cX K y) h2
  · change K.hist.rank (K.occ term hterm) < K.hist.rank y
    change cX.history.rank term < cX.history.rank (K.src y) at h3
    rw [K.occ_rank,rank_src cX K y]
    exact hlt cX _ _ (good_keep cX hterm) (good_src cX K y) h3
  · rw [regH_source,K.src_occ hsel,h4]
    rfl
  · rw [regH_source,K.src_occ hterm,h5]
    rfl
  · change role.word.reindex (rk cX) = final.word.reindex (rk cX)
    rw [h7]

/-- The X raw parent of `K.src y`, when its H image is `q`, is `K.src q`. -/
theorem parent_src (y q : K.hist.NonseedOccurrence)
    (hq : ((rawH cX K).parent y).atom.ref = .birth (K.hist.rank q)) :
    (cX.raw.parent (K.src y)).atom.ref = .birth (cX.history.rank (K.src q)) := by
  have hq' : (cX.raw.parent (K.src y)).atom.ref.reindex (rk cX) = .birth (K.hist.rank q) := hq
  have hg := parent_good cX (K.src_keep y)
  rcases hr : (cX.raw.parent (K.src y)).atom.ref with r | n
  · rw [hr] at hq'
    change EntryRef.seed r = _ at hq'
    cases hq'
  · rw [hr] at hq' hg
    change EntryRef.birth (rk cX n) = _ at hq'
    have hgn : Good cX n := hg
    have e : rk cX n = rk cX (cX.history.rank (K.src q)) :=
      (EntryRef.birth.inj hq').trans (rank_src cX K q)
    rcases lt_trichotomy n (cX.history.rank (K.src q)) with h | h | h
    · exact absurd e (ne_of_lt (hlt cX _ _ hgn (good_src cX K q) h))
    · rw [h]
    · exact absurd e (ne_of_gt (hlt cX _ _ (good_src cX K q) hgn h))

def ancH : AuthenticatedAncestry (rawH cX K) where
  registration := regH cX K
  selected_root := selectedRootH cX K
  declared_parent y := by
    change (AuthSource.reindex (rk cX) (cX.ancestry.registration (K.src y)).source).DeclaredParent
      ((cX.raw.parent (K.src y)).atom.ref.reindex (rk cX))
    exact declaredParent_reindex _ (cX.ancestry.declared_parent (K.src y))
  source_edge y := by
    rcases cX.ancestry.source_edge (K.src y) with hi | ⟨p,hp,he⟩
    · left
      have hi' := initial_reindex (rk cX) hi
      rw [rank_src cX K y]
      exact hi'
    · right
      have hpk : Keep cX p := parentClosed cX _ (K.src_keep y) p hp
      refine ⟨K.occ p hpk,?_,?_⟩
      · rw [rawH_ref,hp,K.occ_rank]
        rfl
      · rw [regH_source,regH_source,K.src_occ hpk,rank_src cX K y]
        exact authSourceEdge_reindex (rk cX) he
  represented_parent y q hq :=
    castDecoration (owner_reindex _ _).symm (owner_reindex _ _).symm
      (decoration_reindex (hlook cX K) (hlt cX) (good_src cX K y) (rank_src cX K y)
        (cX.ancestry.represented_parent (K.src y) (K.src q) (parent_src cX K y q hq))
        (decoration_good cX _))

theorem ancH_source (y : K.hist.NonseedOccurrence) :
    ((ancH cX K).registration y).source =
      AuthSource.reindex (rk cX) (cX.ancestry.registration (K.src y)).source :=
  regH_source cX K y

theorem source_rel (y : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence)
    (h : K.src y = x) :
    SourceTransport.Source (rk cX) (cX.ancestry.registration x).source
      ((ancH cX K).registration y).source := by
  subst h
  exact source_reindex _ _

theorem parent_rel (y : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence)
    (h : K.src y = x) :
    CertificateTransport.Atom (rk cX) (cX.raw.parent x).atom ((rawH cX K).parent y).atom := by
  subst h
  exact atom_reindex_rel (hlook cX K) (hlt cX) (good_src cX K y) (rank_src cX K y) _
      (parent_good cX (K.src_keep y))

theorem direction_rel (y : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence)
    (h : K.src y = x) : ((rawH cX K).parent y).direction = (cX.raw.parent x).direction := by
  subst h
  rfl

theorem alias_rel (y : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence)
    (h : K.src y = x) : ((rawH cX K).sourceAlias y).val = (cX.raw.sourceAlias x).val := by
  subst h
  rfl

theorem parentDecoration_rel (y q : K.hist.NonseedOccurrence) (x p : cX.history.NonseedOccurrence)
    (hx : K.src y = x) (hp : K.src q = p)
    (hX : (cX.raw.parent x).atom.ref = .birth (cX.history.rank p))
    (hH : ((rawH cX K).parent y).atom.ref = .birth (K.hist.rank q)) :
    CertificateTransport.Decoration (rk cX) (cX.ancestry.represented_parent x p hX)
      ((ancH cX K).represented_parent y q hH) := by
  subst hx
  subst hp
  exact decoration_cast_rel _ _ _ _
    (decoration_reindex_rel (hlook cX K) (hlt cX) (good_src cX K y) (rank_src cX K y) _ _)

end Kept

end

end Tile.Construction.Tower.HseKeptAncestry



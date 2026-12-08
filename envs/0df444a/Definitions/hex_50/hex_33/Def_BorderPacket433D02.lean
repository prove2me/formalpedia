-- Prove2me | Definitions.hex_50.hex_33.Def_BorderPacket433D02
-- name    : BorderPacket433D02
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:55:42.204611+00:00
-- url     : https://prove2.me/theorems/5033cc53-3cf7-55ee-ab27-6aa4ee7d65d6
-- title:
--   Transmission and replay of numbered source data
-- statement:
--   The site operands, sources and pin replay procedures specify how a scheduled transmission reads its input and stores the returned data in the allocated arena. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/TransmissionPinsReplay.lean

import Mathlib
import Definitions.hex_21.hex_bc.Def_BorderPacket433D02Part
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.PackedSewnWireFragments
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing PackedHistogram CellAddressCircuit CellAddressViews Inherited ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

open scoped Classical

/-- Stable raw slot of an old row and its endpoint selector. The true selector denotes the source. -/
def ordinal {m : ℕ} : (Fin m × Bool) ≃ Fin (2*m) :=
  ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm m 2))

variable {s m n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (before : Fields s m n C w k w σ) (after : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)

abbrev Pins (τ : Type) (s m n M N w : ℕ) :=
  τ ⊕ ((View s m n s × Fin w) ⊕ (View s M N s × Fin w))

noncomputable def starts : Frame τ (Pins τ s m n M N w) :=
  (parallelFrame ((Views.frame before).subst (Frame.initial old)) (Views.frame after)).withInput

def ptr (i : Fin m) (src : Bool) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.ptr (Layer.edgeEnd i src) j)))

def width (i : Fin m) (j : Fin w) : Expr (Pins τ s m n M N w) :=
  .input (.inl (old (before.edgeWidth i j)))

def live (i : Fin m) (src : Bool) : Expr (Pins τ s m n M N w) :=
  let nonzero := .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (width before old i) (fun _ => .const false))
  let keep := if src then .const true else .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (ptr before old i true) (ptr before old i false))
  .and (.input (.inl (old (present i)))) (.and nonzero keep)

def select (i : Fin m) (src : Bool) : Fragment.Column w → Expr (Pins τ s m n M N w)
  | .inl false => live before old present i src
  | .inl true => .const true
  | .inr (field,j) =>
    match field.val with
    | 0 => ptr before old i src j
    | 1 => .input (.inr (.inl (.inl (Layer.edgeEnd i src),j)))
    | 2 => width before old i j
    | _ => .input (.inr (.inr (.inl (Layer.edgeEnd (retained i) src),j)))

/-- Executable four-word rows on the actual old and sewn cable tables. -/
noncomputable def frame : Frame τ (Fragment.Pin (2*m) w) :=
  (starts before after old).step fun z => select before old present retained (ordinal.symm z.1).1 (ordinal.symm z.1).2 z.2

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRecordPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {s C : ℕ} {E I Orig : Type}

/-- Start of the sole word block requiring a site-major stable sort. -/
def Template.recordStart (T : Template E I Orig s C) :=
  C*2+((List.finRange s).map fun i => (boxWords (T.boxes i)).length).sum+C

/-- Numerical input and dynamic site labels never alter the block's first position. -/
theorem Template.recordStart_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let D := T.directory owner args fields
    (D.headers++D.boxRows++D.counts).length = T.recordStart := by
  intro D
  simp only [List.length_append,OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.headers_length,OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.counts_length,Directory.boxRows,siteRows_length]
  rfl

/-- Reading the actual site owner of each fixed input reference recovers all
keys in the chronological physical scalar stream. -/
theorem Template.recordSlots_keys (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {cells : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.recordSlots.map anchor = ((T.directory cells args fields).recordPieces anchor).map Prod.fst := by
  simp only [Template.recordSlots,Directory.recordPieces,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro i _
  simp only [tag,Template.directory,List.map_replicate,List.map_map,Function.comp_def,List.map_const',OAI.Computability.BorderVNP.CellPacketGeometry.LiveWords.row_length]

/-- Total input field count of the site sort, including the fields of every
live origin, terminal, retained layer and physical padding row. -/
theorem Template.recordSlots_length (T : Template E I Orig s C) (anchor : Fin s → Fin s)
    {owner : Fin s → Fin C} (args : E → ℕ) (fields : Fin s → I → ℕ) :
    ((T.directory owner args fields).recordPieces anchor).length = T.recordSlots.length := by
  simpa only [List.length_map] using (congrArg List.length (T.recordSlots_keys (cells := owner) anchor args fields)).symm

/-- The hardwired word block fits inside the global sparse public source bank. -/
theorem Template.recordRoom (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) :
    T.recordStart+T.recordSlots.length ≤ T.atoms.length := by
  let D := T.directory baseOwner (fun _ => 0) (fun _ _ => 0)
  have hp : (D.headers++D.boxRows++D.counts).length = T.recordStart := T.recordStart_eq ..
  have hs : (D.recordPieces id).length = T.recordSlots.length := T.recordSlots_length id _ _
  have hr := congrArg List.length (D.recordPieces_words id)
  simp only [List.length_map] at hr
  have hw : D.words.length = T.atoms.length := T.wordCapacity ..
  simp only [Directory.words,List.length_append] at hp hw
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

/-- Chronological coverage of a suffix by contiguous intervals, with all starts and ends in bounds. -/
def Partition (limit : ℕ) : ℕ → List Interval → Prop
  | k, [] => k = limit
  | k, p::tail => p.oldStart = k ∧ p.oldStart+p.width ≤ limit ∧ Partition limit (p.oldStart+p.width) tail

/-- A fragment reads consecutive source lanes or clamps its entire predecessor interval to zero. -/
def Good {old next : ℕ} (read : Fin old → Option (Fin next)) (p : Interval) : Prop :=
  ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)

/-- The constant translation of an interval, or the unique zero-clamp label. -/
def label (p : Interval) := p.source.map (fun u => (u : ℤ)-p.oldStart)

variable {old next : ℕ} (read : Fin old → Option (Fin next))

/-- Canonical ends in the suffix beginning at the supplied predecessor lane. -/
def endsFrom (atLane : ℕ) : Finset (Fin old) :=
  Finset.univ.filter fun k => atLane ≤ k.val ∧ ∀ j : Fin old, OAI.Computability.BorderVNP.Packing.SewnField.runStart read j = OAI.Computability.BorderVNP.Packing.SewnField.runStart read k → j ≤ k

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentNormalize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open scoped Classical

/-- Site-local action of one sparse predecessor record on the already compacted suffix. -/
def prependRun (p : Interval) : List Interval → List Interval
  | [] => [p]
  | q::qs => if p.oldStart+p.width = q.oldStart ∧ p.source.map (·+p.width) = q.source then
      ⟨p.oldStart,p.width+q.width,p.source⟩ :: qs else p::q::qs

/-- Chronological interval list obtained by merging only adjacent continuing words. -/
def localRuns (xs : List Interval) := xs.foldr prependRun []

variable {old next : ℕ} (read : Fin old → Option (Fin next))

structure Maximal (k : ℕ) (runs : List Interval) : Prop where
  tiles : Partition old k runs
  positive : ∀ p ∈ runs, 0 < p.width
  good : ∀ p ∈ runs, Good read p
  separate : runs.IsChain (fun p q => label p ≠ label q)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

/-- The intervals belonging to one owner, in their original order. -/
def siteRuns (v : ℕ) (L : List Parsed) : List Interval :=
  L.filterMap (fun x => if x.site = v then some x.run else none)

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open VPVNP.VerifierNetwork ParseBatchSort ParseBatchCounts PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {n w : ℕ}

abbrev bits (w : ℕ) := Fintype.card (Column w)
abbrev rankBits (w : ℕ) := (w+w)+2
abbrev totalBits (w : ℕ) := bits w + rankBits w
abbrev level (n : ℕ) := Nat.clog 2 n

def widthWord (i : Fin n) (j : Fin w) : Expr (Pin n w) := .input (i,.inr (2,j))

def enable (i : Fin n) : Expr (Pin n w) :=
  .and (.input (i,.inl false)) (.not (OAI.Computability.BorderVNP.ParseRecords.eqWord (widthWord i) (fun _ => .const false)))

def normBit : Pin n w → Expr (Pin n w)
  | (i,.inl false) => enable i
  | q => .input q

noncomputable def normalize (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (Frame.initial id).step normBit

def keyBits {α : Type*} (pad dead : α) (site start : Fin w → α) : Fin (rankBits w) → α :=
  Fin.cons pad (Fin.cons dead (ParseBatchLookup.prepend site start))

def raw (i : Fin (2^level n)) (c : Column w) : Expr (Pin n w) :=
  if h : i.val < n then .input (⟨i.val,h⟩,c) else .const false

noncomputable def encode (i : Fin (2^level n)) : Fin (totalBits w) → Expr (Pin n w) :=
  ParseBatchLookup.prepend
    (keyBits (.const (decide (n ≤ i.val))) (.not (raw i (.inl false)))
      (fun j => raw i (.inr (0,j))) (fun j => raw i (.inr (1,j))))
    (fun j => raw i ((Fintype.equivFin (Column w)).symm j))

noncomputable def loaded (n w : ℕ) : Frame (Pin n w) (Pins (level n) (totalBits w)) :=
  (normalize n w).step (fun q => encode q.1 q.2)

def index (i : Fin n) : Fin (2^level n) := i.castLE (Nat.le_pow_clog (by decide) n)

/-- Sort the live sparse rectangle. All four numerical fields and the copy flag remain
attached to their original row. The enabled positive-width rows occupy its initial slots. -/
noncomputable def sortedFrame (n w : ℕ) : Frame (Pin n w) (Pin n w) :=
  (phases (level n) le_rfl (loaded n w)).select (fun q =>
    (index q.1,ParseBatchLookup.lowPin (rankBits w) (Fintype.equivFin (Column w) q.2)))

def rowAt (x : Pin n w → Bool) (i : Fin (2^level n)) (c : Column w) : Bool :=
  if h : i.val < n then x (⟨i.val,h⟩,c) else false

/-- The order used by the exterior interval scan. -/
def Parsed.before (a b : Parsed) : Prop :=
  a.site < b.site ∨ (a.site = b.site ∧ a.run.oldStart ≤ b.run.oldStart)

/-- Output guarantees of the physical sparse sort. The single permutation preserves every
payload bit even in disabled slots. Its enable bit also checks the original width. -/
structure Sorted (x y : Pin n w → Bool) : Prop where
  rows : ∃ π : Equiv.Perm (Fin n), ∀ i,
    (active y i = true ↔ active x (π i) = true ∧ 0 < (parse x (π i)).run.width) ∧
      (∀ c : Column w, c ≠ .inl false → y (i,c) = x (π i,c)) ∧ parse y i = parse x (π i)
  perm : (list y).Perm ((list x).filter (fun p => decide (0 < p.run.width)))
  compact : ∀ i : Fin n, active y i = true ↔ i.val < (list y).length
  ordered : (list y).Pairwise Parsed.before

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing CellEntries TeamContraction ParseBatch
open scoped Classical BigOperators

variable {R r w link V g D : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)

/-- The sewn network and the free slot packing use the same retained original
grid-block host at every literal and pin bit. -/
theorem BlockHosts.groupAligned (p : FreePort R r w) :
    h.groupOwner (freeLane hg room p).1 = h.bundle.layout.attach p := by
  let u := publicPortEquiv R r w link (.inl p)
  change h.host (u.1,(teamOrdinal u).val/g) = N.attach (physical u)
  rw [h.attach,teamOrdinal_val]
  rfl

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    {physical : PublicPort R r (G.program.length+t) link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalTileLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

open scoped Classical

variable {R r w link g : ℕ}

/-- Fine inputs after sewing, with both ends of a cable distinguished. -/
abbrev Slot (R r w link g : ℕ) :=
  FreePort R r w ⊕ (Bool × Σ c : Cables R r w link g, Fin (cableWidth c))

/-- Decode the public port of a free bit or a physical cable bit. -/
noncomputable def port (R r w link g : ℕ) : Slot R r w link g ≃ PublicPort R r w link :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.refl Bool).prodCongr (cableBits R r w link g))).trans
    (publicPortEquiv R r w link)

/-- The slot at a lane of a tile, including the unoccupied suffix of the final tile. -/
noncomputable def lookup (u : Fin (R+1)) (tile : ℕ) (j : Fin g) : Option (Slot R r w link g) :=
  if h : tile*g+j.val < r*(2*w+R*link) then
    some ((port R r w link g).symm (u,finProdFinEquiv.symm ⟨tile*g+j.val,h⟩)) else none

/-- An occupied lane is identified uniquely by its original team and ordinal. -/
theorem lookup_some (u : Fin (R+1)) (tile : ℕ) (j : Fin g) (a : Slot R r w link g) :
    lookup u tile j = some a ↔ (port R r w link g a).1 = u ∧
      (teamOrdinal (port R r w link g a)).val = tile*g+j.val := by
  unfold lookup
  split
  next h =>
    rw [Option.some.injEq,Equiv.symm_apply_eq]
    constructor
    · intro H
      rw [← H]
      exact ⟨rfl,congrArg Fin.val (finProdFinEquiv.apply_symm_apply _)⟩
    · rintro ⟨hu,hj⟩
      exact Prod.ext hu.symm (finProdFinEquiv.symm_apply_eq.mpr (Fin.ext hj.symm))
  next h =>
    constructor
    · intro H; cases H
    · rintro ⟨_,hj⟩
      exact (h (hj ▸ (teamOrdinal (port R r w link g a)).isLt)).elim

/-- Unoccupied lanes are exactly those after the processor array. -/
theorem lookup_none (u : Fin (R+1)) (tile : ℕ) (j : Fin g) :
    lookup (r := r) (w := w) (link := link) u tile j = none ↔ r*(2*w+R*link) ≤ tile*g+j.val := by
  unfold lookup
  split <;> simp_all

/-- Absolute processor-array position of the first lane of this directed cable end. -/
def cableStart (s : Bool) (c : Cables R r w link g) :=
  c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link + (pieceBounds (fieldStart w (2*w+R*link) link) g c).1

/-- Cable bit ordinals form an affine interval in the original physical input. -/
theorem cable_ordinal (hg : 0 < g) (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val = cableStart s c+j.val := by
  change (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val = _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  dsimp only
  rw [pieceOffset_eq_start_add _ _ hg c j]
  change c.1.2.val*(2*w+R*link)+(w+((fieldRank c.1.1 s).val*link+_)) =
    c.1.2.val*(2*w+R*link)+w+(fieldRank c.1.1 s).val*link+_+j.val
  omega

/-- The team at a sewn cable end is the same original team at each lane. -/
theorem cable_team (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    (port R r w link g (.inr (s,⟨c,j⟩))).1 = fieldTeam c.1.1 s := by
  change (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j))).1 = _
  rw [publicPortEquiv_exterior]

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldLanes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Free] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- A previously visible bit has become a grouped free lane or one endpoint of
a true external cable, possibly a loop at the same retained host. -/
def bundleLane (v : N.Site) :
    (t : Free ⊕ (Bool × (Σ c, Fin (cw c)))) → (FineView.layout N lane).attach (B.ports t) = v → InputLane out v
  | .inl f,h => .inr ⟨⟨(freeLane f).1,(aligned f).trans h⟩,(freeLane f).2⟩
  | .inr (false,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩,j⟩
  | .inr (true,⟨c,j⟩),h => .inl ⟨⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩,j⟩

local notation "slot" => bundleLane N lane B gw freeLane owner aligned

/-- Pull back each original incidence bit through the actual fine view,
exterior cable pairing, and grouping of the free literal and pin slots. -/
noncomputable def sewnLane (v : N.Site) : InputLane N v → Option (InputLane out v)
  | .inl ⟨e,j⟩ => some (.inl ⟨⟨.inl e.val,e.property⟩,j⟩)
  | .inr ⟨a,j⟩ =>
    if h : ∃ p, lane p = ⟨a.val,j⟩ then
      let p := h.choose
      have hp : (FineView.layout N lane).attach p = v :=
        (congrArg (fun k : Σ a, Fin (width a) => N.attach k.1) h.choose_spec).trans a.property
      some (slot v (B.ports.symm p) ((congrArg (FineView.layout N lane).attach (B.ports.apply_symm_apply p)).trans hp))
    else none

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp)

/-- Old and new physical site ordinals use their own current edge and port
directories. A missing fine lane has no new source ordinal. -/
noncomputable def sewnRead (v : N.Site) (i : Fin (incoming N v)) : Option (Fin (incoming out v)) :=
  Option.map (sourceOrder out edge port v)
    (sewnLane N lane B gw freeLane owner aligned v ((sourceOrder N oldEdge oldPort v).symm i))

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldPortCover
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew
open scoped BigOperators Classical

variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (v : N.Site)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- The actual old physical wire occupies one interval at its new named sparse row. -/
noncomputable def wireInterval (e : Incident N v) : Interval :=
  ⟨wireStart N oldEdge oldPort v e,N.width e.val,
    some (wireStart out edge port v ⟨.inl e.val,e.property⟩)⟩

/-- Relocate an individual port's within-word interval to the actual old incidence ordinal. -/
def atOffset (start : ℕ) (p : Interval) : Interval := ⟨start+p.oldStart,p.width,p.source⟩

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalTileFree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.TileRuns

variable {R r w link g : ℕ}
local notation "stride" => 2*w+R*link

theorem free_outside (f : FreePort R r w) (p : Fin r) :
    (teamOrdinal (port R r w link g (.inl f))).val < p.val*stride+w ∨
    p.val*stride+w+R*link ≤ (teamOrdinal (port R r w link g (.inl f))).val := by
  obtain ⟨u,t,z⟩ := f
  have before (h : t < p) : (t.val+1)*stride ≤ p.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  have after (h : p < t) : (p.val+1)*stride ≤ t.val*stride :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rcases z with z | z
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inl z)))).val
    rw [publicPortEquiv_literal,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega
  · change (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val < _ ∨ _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inl (u,t,.inr z)))).val
    rw [publicPortEquiv_pin,teamOrdinal_val]
    dsimp only
    have hz := z.isLt
    rcases lt_trichotomy t p with h | rfl | h
    · have hb := before h; rw [Nat.succ_mul] at hb; omega
    · omega
    · have hb := after h; rw [Nat.succ_mul] at hb; omega

theorem cable_inside (s : Bool) (c : Cables R r w link g) (j : Fin (cableWidth c)) :
    let a := (teamOrdinal (port R r w link g (.inr (s,⟨c,j⟩)))).val
    c.1.2.val*stride+w ≤ a ∧ a < c.1.2.val*stride+w+R*link := by
  change _ ≤ (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val ∧
    (teamOrdinal (publicPortEquiv R r w link (.inr (s,c.1.1,c.1.2,pieceOffset _ _ c j)))).val < _
  rw [publicPortEquiv_exterior,teamOrdinal_val]
  have rank := Nat.mul_le_mul_right link (Nat.succ_le_of_lt (fieldRank c.1.1 s).isLt)
  rw [Nat.succ_mul] at rank
  have hj := (pieceOffset _ _ c j).isLt
  dsimp only
  omega

/-- Literal and pin ranges form at most one free run inside a tile no wider than a partner field.
The pin suffix of one processor and the literal prefix of the next use consecutive free lanes. -/
theorem free_between (small : g ≤ link) (u : Fin (R+1)) (tile : ℕ) {i j k : Fin g} (hi : i ≤ j) (hk : j ≤ k)
    (a b : FreePort R r w)
    (ha : lookup (link := link) u tile i = some (.inl a)) (hb : lookup (link := link) u tile k = some (.inl b)) :
    ∃ f : FreePort R r w, lookup (link := link) u tile j = some (.inl f) := by
  obtain ⟨_,eA⟩ := (lookup_some ..).mp ha
  obtain ⟨_,eB⟩ := (lookup_some ..).mp hb
  have hi' : i.val ≤ j.val := hi
  have hk' : j.val ≤ k.val := hk
  cases H : lookup (r := r) (w := w) (link := link) u tile j with
  | none =>
    have h := (lookup_none ..).mp H
    have hB := (teamOrdinal (port R r w link g (.inl b))).isLt
    omega
  | some f =>
    rcases f with f | ⟨s,c,t⟩
    · exact ⟨f,rfl⟩
    obtain ⟨_,eT⟩ := (lookup_some ..).mp H
    obtain ⟨t₁,t₂⟩ := cable_inside s c t
    obtain left | left := free_outside (link := link) (g := g) a c.1.2 <;>
      obtain right | right := free_outside (link := link) (g := g) b c.1.2
    all_goals
      have hR := (fieldRank c.1.1 s).isLt
      have cap := Nat.mul_le_mul_right link (show 1 ≤ R by omega)
      rw [Nat.one_mul] at cap
      have fit := k.isLt
      omega

end Diagonal.ExternalSew.TileRuns

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionOriginal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route
variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

variable (wire : ∀ e : Incident (N.subdivide route) (.inl v), Fin ((N.subdivide route).width e.val) → Bool)
    (port : ∀ p : Attached (N.subdivide route) (.inl v), Fin (bits p.val) → Bool)

/-- The actual sparse original-site program after endpoint subdivision. -/
noncomputable def originalProgram (s : Site) : Site :=
  s.retain (incoming G (.inl v)) (cuts N route v oldID newID portID)

/-- Extending a real previously installed history through the new endpoint layer. -/
noncomputable def originalRetention {birth s : Site} (past : birth.Retention s)
    (size : s.incoming = incoming N v) :
    birth.Retention (originalProgram N route v oldID newID portID s) :=
  .layer past _ (read N route v oldID newID portID ∘ Fin.cast size)
    ((covers N route v oldID newID portID).castOld size)

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthScalarLimits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile BankSite BankJoint BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The two data-dependent arguments are the expanded tile load and the old
bin population. The latter covers the untrimmed ordinals of empty hook rows. -/
noncomputable def birthScalarLimit (M B : ℕ) :=
  3 + birthWordCoefficient e*(birthCapacity e M+1) + 2*birthCapacity e M + 2*B + 1

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScatterWriterSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.CubeLengths RoutingISA.Transmission BorderVNP.Cube
open BorderVNP.Cube.Physical

variable {n blocks K h w R : ℕ}

theorem public_image_word (ar : CubeArena.Layout) (original : ℕ → ℕ) (pub : Arg → Word w)
    (cells : CellBanks.Layout) (pairs : PairDirectory.Layout) (data : DataWriter.Layout) (afterCells afterPairs : Memory w)
    (storedCells : readings afterCells = cells.written original cells.cells)
    (storedPairs : PairDirectory.Image pairs (readings afterCells) pairs.count (readings afterPairs))
    (cellDir : cells.dest = ar.hostDirectory) (pairDir : pairs.table = ar.pairDirectory) (rows : data.output = ar.records)
    (j : ℕ) (low : j < ar.pairDirectory) (other : j ≠ (pub 0).val+13) :
    readings (DataWriter.publish data pub afterPairs) j = original j := by
  have hostAfter : ar.pairDirectory ≤ ar.hostDirectory := Nat.le_add_right _ _
  have rowsAfter : ar.hostDirectory ≤ ar.records := Nat.le_add_right _ _
  have cc := cells.written_outside original cells.cells j (Or.inl (cellDir ▸ low.trans_le hostAfter))
  have pp := storedPairs.outside j (Or.inl (pairDir ▸ low))
  have dd : DataWriter.publish data pub afterPairs j = afterPairs j := by
    unfold DataWriter.publish
    rw [Function.update_of_ne other]
    exact Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (rows ▸ (low.trans_le hostAfter).trans_le rowsAfter))
  exact (congrArg Fin.val dd).trans (pp.trans ((congrFun storedCells j).trans cc))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentJoin
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing VPVNP.VerifierNetwork

variable {σ : Type} [Fintype σ] {n m w : ℕ}
variable (left : Frame σ (Pin n w)) (right : Frame σ (Pin m w))

def selectJoined (p : Pin (n+m) w) : Pin n w ⊕ Pin m w :=
  Fin.addCases (fun i => Sum.inl (i,p.2)) (fun j => Sum.inr (j,p.2)) p.1

/-- The complete physical operand list has the wire rectangle followed by the retained
port rectangle, with a common input valuation and exactly the sum of their gate counts. -/
noncomputable def joinFrame : Frame σ (Pin (n+m) w) := (parallelFrame left right).select selectJoined

def row {a : ℕ} (x : Pin a w → Bool) (i : Fin a) := if active x i then some (parse x i) else none

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomGridSite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

/-- Every source in an arbitrary private box is listed at most once per factor. -/
theorem count_le_length (fs : List Factor) : count fs ≤ fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [count] <;> omega

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "fs" => GridBoxes.factors N cell v siteID edgeID portID rules

/-- Actual integer bounds, including the two public capacities, for the cell's
physical work slab in each copy. -/
noncomputable def slab (capFine capReport : ℕ) (hf : GridBoxes.stride N cell v ≤ capFine)
    (hs : Fintype.card {u : N.Site // cell u = v} ≤ capReport) : Slab where
  guessed := guessedSize N cell v
  supplied := suppliedSize N cell v
  capFine := capFine
  incoming := incoming G v
  used := count fs
  capReport := capReport
  fineFits := hf
  reportFits := (count_le_length fs).trans (by simpa only [factors,List.length_map,siteList_length] using hs)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBankLanes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

/-- The actual equalities on a copy's five address intervals. All the bit
addresses are relative to the start of that copy. -/
def Slab.Checks (s : Slab) (read : ℕ → Bool) (u : Fin s.supplied → Bool)
    (x : Fin s.incoming → Bool) (use : Fin s.used → Bool) : Prop :=
  (∀ k : Fin s.supplied, read (s.guessed+k.val) = u k) ∧
  (∀ k < s.capFine-(s.guessed+s.supplied), read (s.guessed+s.supplied+k) = false) ∧
  (∀ k : Fin s.incoming, read (s.capFine+k.val) = x k) ∧
  (∀ k : Fin s.used, read (s.orig+k.val) = use k) ∧
  ∀ k < s.capReport-s.used, read (s.orig+s.used+k) = false

/-- Physical prefix, input and padding checks are equivalent to the typed lane
condition of the complete work-bank bijection, including empty ranges. -/
theorem Slab.checks_iff (s : Slab) (read : ℕ → Bool) (u x use) :
    s.Checks read u x use ↔ s.Lanes u x use (fun k => read k.val) := by
  have hf := s.fineFits
  have hr := s.reportFits
  have he : s.stride = s.orig+s.capReport := rfl
  have ho : s.orig = s.capFine+s.incoming := rfl
  constructor
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨fun k j hk => (congrArg read hk).trans (hu j),?_,fun k j hk => (congrArg read hk).trans (hx j),fun k j hk => (congrArg read hk).trans (hm j),?_⟩
    · intro k h1 h2
      have hz' := hz (k.val-(s.guessed+s.supplied)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hz'
    · intro k h1
      have hk := k.isLt
      have hp' := hp (k.val-(s.orig+s.used)) (by omega)
      simpa only [Nat.add_sub_of_le h1] using hp'
  · rintro ⟨hu,hz,hx,hm,hp⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j
      exact hu ⟨s.guessed+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hz ⟨s.guessed+s.supplied+k,by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
    · intro j
      exact hx ⟨s.capFine+j.val,by have := j.isLt; omega⟩ j rfl
    · intro j
      exact hm ⟨s.orig+j.val,by have := j.isLt; omega⟩ j rfl
    · intro k hk
      exact hp ⟨s.orig+s.used+k,by omega⟩ (by dsimp only; omega)

/-- The genuine initial wire guesses biject with work assignments passing all
physical address constraints. Each represented copy still has independent wires. -/
noncomputable def Slab.checkedGuessEquiv (s : Slab) (b : ℕ) (u : Fin b → Fin s.supplied → Bool)
    (x : Fin b → Fin s.incoming → Bool) (use : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Checks
        (fun j => if h : j < s.stride then bank (finProdFinEquiv (c,⟨j,h⟩)) else false) (u c) (x c) (use c)} :=
  (s.bundleGuessEquiv b u x use).trans (Equiv.subtypeEquivRight (fun bank => by
    apply forall_congr'
    intro c
    rw [s.checks_iff]
    simp only [Fin.is_lt,dite_true,Fin.eta]))

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomSiteForced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ns ne np qe qa : ℕ} (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)
variable (rules : ∀ u : {u : N.Site // cell u = v}, Rule N u.val)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner

/-- Canonical single-copy public input read from the actual repeated cable or grouped
port in the current site's physical incidence suffix. -/
noncomputable def copyInput (copies stride : ℕ) (bank : ℕ → Bool) (i : Fin copies) (k : Fin (incoming G v)) : Bool :=
  bank (copies*stride+(sourceOrder (BottomRepeat.wide G copies) channelID groupID v
    (BottomRepeat.repeatInput G v copies i ((sourceOrder G channelID groupID v).symm k))).val)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse

open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- The fragment pins and the work and total-size words supplied for each interval. -/
abbrev Input (n w : ℕ) := Fragment.Pin n w ⊕ (Fin n × Bool × Fin w)

variable {n w : ℕ}

def lit (a : ℕ) (j : Fin w) : Expr (Input n w) := .const (a.testBit (w-1-j.val))

def raw (i : Fin n) (k : Fin 4) (j : Fin w) : Expr (Input n w) := .input (.inl (i,.inr (k,j)))

def plus (i : Fin n) (b : Bool) (k : Fin 4) :=
  addWord (fun j : Fin w => (.input (.inr (i,b,j)) : Expr (Input n w))) (raw i k)

def scalar (i : Fin n) (k : Fin 9) (j : Fin w) : Expr (Input n w) :=
  ![.and (.input (.inl (i,.inl true))) (lit 1 j),lit 1 j,raw i 2 j,plus i false 1 j,
    lit 0 j,lit 1 j,plus i true 3 j,lit 0 j,lit 1 j] k

def expr : Pins (Row n) (Payload n w) w → Expr (Input n w)
  | .inl ((i,b),.inl ()) => .and (.input (.inl (i,.inl false))) (if b then .input (.inl (i,.inl true))
      else .not (.input (.inl (i,.inl true))))
  | .inl ((i,_),.inr j) => raw i 0 j
  | .inr (i,k,j) => scalar i k j

/-- The actual Boolean field emitter on the interval frame and the two looked-up prefix words. -/
noncomputable def frame (n w : ℕ) := (Frame.initial (id : Input n w → _)).step (expr (n:=n) (w:=w))

def baseWord (x : Input n w → Bool) (i : Fin n) (b : Bool) := value fun j => x (.inr (i,b,j))

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnRecordSection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField ParseBatchSort VPVNP.VerifierNetwork CellSparse
open scoped Classical

variable {n w : ℕ} {V : Type*}

/-- Stable interval list at one sparse physical site number. -/
def runsAt (xs : List Fragment.Parsed) (key : ℕ) :=
  xs.filterMap fun p => if p.site=key then some p.run else none

def decode {n w : ℕ} (x : Input n w → Bool) (i : Fin n) :=
  if Fragment.active (x ∘ Sum.inl) i then some (Fragment.parse (x ∘ Sum.inl) i) else none

variable {R B σ : Type*} [Fintype R] [Fintype B] [Fintype σ]

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnTileSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V

local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site) (a : Attached N v) (i : Fin copies)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v

/-- A copy-local port lane as seen at the old site's actual physical ordinal. -/
noncomputable def copyRead (k : Fin g) : Option (Fin (incoming out v)) :=
  read₀ (ord (.inr ⟨a,finProdFinEquiv (i,k)⟩))

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive InheritedBank Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Store the selected histogram's cumulative bank fields under its second dense row ordering. -/
noncomputable def saveBankData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  let sewn := (F.stage i c).bankRecordData e q data
  transferData (S.stored i c q).symm ⟨sewn.prior, sewn.payload⟩

set_option maxHeartbeats 2000000 in
/-- Follow the original child ordinals, sew their bank fields, and save at the selected destination rows. -/
noncomputable def replayBankRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveBankData S i c q.2 data

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPrivateSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- Reindex the incidence width while leaving the full private program and its history in place. -/
def Site.Lineage.castWidth {m n : ℕ} (s : Site.Lineage m) (h : m = n) : Site.Lineage n :=
  ⟨s.birth,s.program,s.retention,s.size.trans h⟩

open Crossing

/-- Reindex the synthesized finite-port instance at a recursive boundary. -/
theorem incoming_instances {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (v : N.Site)
    {f g : Fintype P} : @Inherited.incoming D P f bits N v = @Inherited.incoming D P g bits N v :=
  congrArg (fun i => @Inherited.incoming D P i bits N v) (Subsingleton.elim f g)

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Shortening.CombiningStep
open Diagonal.ExternalSew Diagonal.CellEntries Epoch.Round
open scoped Classical

attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m k d d' : ℕ} [NeZero D] {P I K B : Type} [Fintype P] [Fintype I] [Fintype B] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (e : PaidIdentity K D m) (s : Stage m B d' child) (q : s.Index e)
    (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seedName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)

namespace Stage

end Stage

section Storage

variable {E : ℕ} {Q : Type} {widths : Q → ℕ} (p saved : PlacedPack D Q widths K I d)
    (edges : p.pack.layout.Edge ↪ Fin E) (stored : saved = p.dense edges)

/-- The actual second cable sort and the equality transporting it to the saved state. -/
noncomputable def privateStorage : Storage p.pack.layout saved.pack.layout := by
  rw [stored]
  exact Storage.dense _ edges

/-- Transport all installed programs through the second cable sort. Finiteness instances
for the same nested ports may be synthesized differently on the two sides. -/
noncomputable def carryPrivatePrograms {fin fin' : Fintype Q}
    (old : @Site.Programs D Q fin widths p.pack.layout) : @Site.Programs D Q fin' widths saved.pack.layout := by
  subst saved
  letI := fin
  exact fun v => (old v).castWidth ((dense_incoming p.pack.layout edges v).symm.trans (incoming_instances _ _))

end Storage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames)

variable (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- Carry the entire selected sewn site program through the actual dense cable save. -/
noncomputable def savePrivatePrograms (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout) :
    Site.Programs (view (i.val+1) (F.advance i c q)).pack.layout := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q)
    (rows.ports (i.val+1)) (rows.seeds i) number
  exact carryPrivatePrograms (st.result e q) _ (store.number i c q) (store.stored i c q) next

/-- Host transport at the second dense save in the attained history. -/
noncomputable def siteStorage : DenseReplay.Saved F := fun i c q =>
  privateStorage ((F.stage i c).result e q) _ (store.number i c q) (store.stored i c q)

/-- Full private programs, including all earlier work tapes, on every attained saved histogram. -/
noncomputable def replayPrivatePrograms :
    (n : ℕ) → (hn : n ≤ rounds) → (a : Leaves k (A 0) n) →
    (initial : ∀ v : (parallelLeaves (fun x => (view 0 x).pack) n a).layout.Site, Site.Lineage
      (incoming (parallelLeaves (fun x => (view 0 x).pack) n a).layout v)) →
    (q : (F.system.histories n hn a).Index) →
    Site.Programs (view n (RowTrace.state F.system n hn a q)).pack.layout
  | 0, _, _, initial, _ => fun v => (initial v).castWidth (incoming_instances _ _)
  | n+1, hn, a, initial, q => by
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let old (j : Fin k) := replayPrivatePrograms n hl.le (a j) (fun v =>
      (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))) (q.1 j)
    exact F.savePrivatePrograms store rows number i c q.2 old

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalGroupedHosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- Use the actual grouped argument's attachment. An index outside the initial
rectangle reads the first tile, the same convention as the bottom deck grid. -/
def attachedHosts : BlockHosts (FineView.layout L (groupedLane G tiles pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) tiles) := by
  refine ⟨fun z => L.attach ((teamBlocks groups copies count z.1).1,if hi : z.2 < tiles then ⟨z.2,hi⟩ else ⟨0,pos⟩),?_⟩
  intro p
  let a := groupedLane G tiles pos groups copies count p
  let g := blockWidth (r*n) tiles
  have coords := groupedLane_coordinates G pos groups copies count p
  have index : (teamOrdinal p).val/g < tiles := coords.2.1 ▸ a.1.2.isLt
  change L.attach a.1 = _
  apply congrArg L.attach
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have raw : (rawBlock g p).2 = (teamOrdinal p).val/g := by rw [teamOrdinal_val]; rfl
    rw [raw,dite_eq_left index]
    exact coords.2.1

/-- The static pointer name used for each original team and block. -/
def attachedName (offset : Fin groups → ℕ) (copies team block : ℕ) : ℕ :=
  if h : team/copies < groups then offset ⟨team/copies,h⟩+block else 0

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryFinalDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open Crossing Shortening CellSparse CellSparse.Packet Packing Packing.Inherited RoutingISA.CellPacket

variable {s C : ℕ} {Orig A : Type}

/-- The actual per-cell task constructed from its numeric source ranges,
externals, one-copy tables, and the site-major geometry output. -/
def Directory.placed (G : Directory (Fin s) Orig C) (c : Fin C) (H : ℕ) (slot : Orig → ℕ)
    (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ) (external : List Bool) : Placed Orig :=
  ⟨G.privateWires c,G.cellBoxes c,G.cellRecords c,G.reports c,slot,H,fs,pub,desc,ext,scratch,burst,external⟩

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

end CellPacketGeometry.SiteWords

namespace RoutingISA.CellPacket.Supplement

open CellSparse
variable {Orig : Type}

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionPrivatePrograms
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- Carry the earlier birth program and its complete observation fibers across the
actual first-hop, last-hop and exterior-port copies at this site. -/
noncomputable def originalLineage (prior : Site.Lineage (incoming N v)) :
    Site.Lineage (incoming (N.subdivide route) (.inl v)) :=
  ⟨prior.birth,originalProgram N route v oldID newID portID prior.program,
    originalRetention N route v oldID newID portID prior.retention prior.size,rfl⟩

/-- The subdivided pack installs the original endpoint programs at retained sites
and the one-row equality program at every actual intermediate hop. -/
noncomputable def subdividePrivatePrograms (prior : Site.Programs N) : Site.Programs (N.subdivide route)
  | .inl v => originalLineage N route v oldID newID portID (prior v)
  | .inr j => relayLineage N route newID portID j

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Cover Crossing Shortening InheritedBank CellAddresses
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (routes : N.WireRoutes) (oldID : N.Edge ↪ Fin m)
    (newID : (N.subdivide routes).Edge ↪ Fin n) (portID : P ↪ Fin np)

theorem input_rows (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site) :
    Fintype.card (Incident N v) + Fintype.card (Attached N v) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  let equiv : Incident N v ≃ {c : N.Edge // True ∧ (N.src c = v ∨ N.dst c = v)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩
  rw [Fintype.card_congr equiv]
  have h := tieRows_le N ex prior payload (fun _ => True) v
  unfold tieRows at h
  convert! h using 1
  congr! 2

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryFlatPrivateSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype

variable {D k : ℕ} {K : Type*} {P : Type} [Fintype P] {bits : P → ℕ} {X : Type*} (leaf : X → Pack D P bits K)

/-- Present the initial private banks in the nested child order of the actual history. -/
noncomputable def nestedPrivatePrograms :
    (n : ℕ) → (flat : Fin (k^n) → X) → (∀ i, Site.Programs (leaf (flat i)).layout) →
    Site.Programs (parallelLeaves leaf n (leavesEquiv k _ n flat)).layout
  | 0, _, initial => fun v => (initial 0 v).castWidth (incoming_instances _ _)
  | n+1, flat, initial => fun ⟨j,v⟩ => by
    let sub := fun i : Fin k => fun z => flat (copyIndex k n (i,z))
    let children := fun i : Fin k => (parallelLeaves leaf n (leavesEquiv k _ n (sub i))).layout
    let prior := nestedPrivatePrograms n (sub j) (fun z => initial (copyIndex k n (j,z))) v
    exact prior.castWidth ((Inherited.Parallel.incoming_eq children j v).symm.trans (incoming_instances _ _))

namespace Program

variable {m rounds : ℕ} [NeZero D] {K : Type} [Field K] {I : Type} [Fintype I]
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
    (flat : Fin (k^rounds) → A 0) (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)

/-- The completed inner history's site programs, on the flattened ports of this output epoch. -/
noncomputable def flatPrivatePrograms : Site.Programs (flattenPack rounds (F.terminal flat q).pack).layout := by
  let src := nestedPrivatePrograms (fun z => (view 0 z).pack) rounds flat initial
  let final := F.replayPrivatePrograms store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q
  exact fun v => (final v).castWidth ((incoming_instances _ _).trans (Flat.incoming_eq rounds (F.terminal flat q).pack v).symm)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySewnTagModels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical

variable {D ae ap be bp : ℕ} {A P U Free Cable : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {width : A → ℕ} (N : Network D A width) (lane : P ↪ Σ a, Fin (width a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)

local notation "out" => Network.packExternal (Bundle.layout B) gw owner
local notation "read₀" => sewnRead N lane B gw freeLane owner aligned oldEdge oldPort edge port

/-- The same vertex and birth program, with the physical sewn incidence
bank appended by the zero and copy interval records. -/
noncomputable def sewnPrograms : Site.Programs out := fun v =>
  let s := progs v
  let read := read₀ v ∘ Fin.cast s.size
  ⟨s.birth,stage s.program (incoming out v) (intervals read),.forced s.retention read,rfl⟩

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnWireRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D : ℕ} {A : Type} {bits : A → ℕ} (L : Network D A bits)

/-- One live source interval for each positive-width old cable at a physical site. -/
abbrev Incidences := Σ v : L.Site, {z : Incident L v // 0 < L.width z.val}

variable {m : ℕ} (edgeID : L.Edge ↪ Fin m)

/-- The source owns a loop's unique row. Every other cable has two distinct physical ends. -/
noncomputable def index (a : Incidences L) : Fin (2*m) :=
  ordinal (edgeID a.2.val.val,decide (L.src a.2.val.val = a.1))

variable {s n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)
variable (siteID : L.Site ↪ Fin s) (portID : A ↪ Fin n) (x : τ → Bool)
variable (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
variable (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnWireImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (L : Network D A bits)
variable (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
variable {σ : Type} [Fintype σ] (F : Fields s m n C w k w σ) (p : Params) (name : ℕ → ℕ → ℕ)
variable (present : Fin m → σ)

/-- The stable appended cable rectangle begins after all retained cable slots. -/
def retainedRow (m extra : ℕ) (i : Fin m) : Fin (m+extra) := finSumFinEquiv (.inl i : Fin m ⊕ Fin extra)

/-- The public four-word fragment rows on the concrete pre-sew and appended post-sew fields. -/
noncomputable def sewnFrame : Frame (σ ⊕ Bool) (Fragment.Pin (2*m) w) :=
  frame F (FieldExport.fields F p name) Sum.inl present (retainedRow m p.slots)

variable (hp : p.Valid) {P : Type} (lane : P ↪ Σ a, Fin (bits a))
variable {physical : PublicPort p.R p.processors p.literal p.link ≃ P}
variable (hosts : BlockHosts (FineView.layout L lane) physical p.g)
variable (x : σ ⊕ Bool → Bool)
variable (pre : Views.EndpointData L F siteID edgeID portID (x ∘ Sum.inl))
variable (post : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name)
    siteID (mergedEdges p hp edgeID) finProdFinEquiv.toEmbedding x)
variable (oldFit : ∀ v, incoming L v < 2^w) (newFit : ∀ v, incoming (finalLayout p hosts) v < 2^w)

variable (live : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range edgeID)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteBottomGridFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FiniteBottom

open Crossing CellSparse CellAddresses GridBoxes Inherited
open scoped BigOperators Classical

variable {D m n s : ℕ} {P C : Type} [Fintype P] {bits : P → ℕ}
  (N : Network D P bits) (cell : N.Site → C) (v : C)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  {F : Type*} [Field F] [Fintype F]

/-- Physical fine lanes in the exact order used by the little-endian row directory. -/
noncomputable def scalarAddresses (z : {i : N.Site // cell i = v}) : List ℕ :=
  List.ofFn fun i : Fin (Fintype.card (FieldDirectory.Lane N z.val)) =>
    (lane N cell v edgeID portID z ((Fintype.equivFin _).symm i)).val

/-- One immutable gadget factor for a fine site, storing the true field row IDs. -/
noncomputable def scalarFactor (T : N.Tables F) (z : {i : N.Site // cell i = v}) : Factor :=
  .gadget (scalarAddresses N cell v edgeID portID z) (FieldDirectory.rowIds N T z.val)

/-- The single-copy directory lists every retained fine site in physical site-name order. -/
noncomputable def scalarFactors (T : N.Tables F) : List Factor :=
  (siteList N cell v siteID).map (scalarFactor N cell v edgeID portID T)

end Packing.FiniteBottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingControls
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

open BinPackingGames.Foundations.Complexity.CookLevin
open OAI.Computability.VPVNP.VerifierNetwork (spliceCore)

/-- The extended length-only packet points field 92 at the addressed control vector.
The other routing fields are supplied by the ordinary routing extension. -/
def controlsExtension (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81) : Word W :=
  if i.val+31 = 92 then word W (controlsBase origin m C J A) else extension other origin m C J i

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig I J : Type}

def readScalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (j : ℕ) :=
  if h : j<(S.tags r).length then S.scalar x r ⟨j,h⟩ else 0

/-- The stored scalar field, or the shared final anchor offset. Final absolute
binding rows ignore the offset inputs. Inactive anchor operands can be zero. -/
def scalarArgs (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (row : Slot a R U) : Field cap → ℕ
  | .inl b => (siteOf x y row).elim 0 (if b then box else off)
  | .inr j => match row with
    | .inr (some (.inl r)) => readScalar S x r j.val
    | .inr (some (.inr u)) => readScalar L y u j.val
    | _ => 0

/-- Direct numeric interpretation of every static slot in the true history
template. It is defined for inactive slots as well as live ones. -/
def rowRecords (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) : Slot a R U → List Record
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [((S.typed x r).shift ((name a x r).elim 0 off)).rebaseBox ((name a x r).elim 0 box)]
  | .inr (some (.inr u)) => [L.typed y u]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryAnchors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited Packing.BankPacket Packing.Word FrozenTape LiveWords SiteWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

/-- The branch directory fed by the actual public numeric source columns,
then stably regrouped at the physical site anchors by the native geometry. -/
def directory : SiteWords.Directory (Fin (roster a S L).length) Orig (C+1) :=
  let T := template S L boxes sh lh priv rep
  let words := fun i => scalarArgs S L x y off box ((roster a S L).get i)
  (T.directory (cellOf S L x y cells) args words).regroup (anchor S L x y)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOriginalRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords

variable {a C cap d t entries : ℕ} {R B U V E : Type}

/-- An original site receives its immutable one-copy description. All other
anchors contain only public one-copy factor tables in their prescribed order. -/
noncomputable def originalBoxes (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
    (i : Fin a) : List (Source.Box (Fin entries)) :=
  (Function.partialInv entry i).elim ((known i).map Sum.inl) fun j => [.inr j]

variable (S : Schema R B) (L : Schema U V) (entry : Fin entries ↪ Fin a) (known : Fin a → List (List Factor))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Cover Cover.AddressCircuit Shortening Shortening.PublicCapacity
open Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.CellAddressPhysical
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D q d V E n C w b : ℕ} {I : Type} {Move σ : Type*} [Fintype I] [Fintype Move] [Fintype σ]
    (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)

/-- One pass through the history output and the cell catalog, retaining every sparse row. -/
noncomputable def boundFrame (cf : C ≤ 2^b) (route : Frame σ (RouteRows.Pins Move q (d+1) V E w))
    (aux : Frame σ (Fin V × Fin w)) : Frame σ (Wires Move q d V E w b) :=
  let raw := parallelFrame route aux
  let pick := Frame.initial (Sum.inl : RouteRows.Pins Move q (d+1) V E w → _ ⊕ (Fin V × Fin w))
  let compute := ((frame enum number cf Move).subst pick).withInput.subst raw
  (constants _).subst compute

def routed (i : RouteRows.Pins Move q (d+1) V E w) : Wires Move q d V E w b := .inl (.inl (.inl i))

/-- Fixed port pointers and lengths read through the two constant wires. All cable
and site values read the shared history computation. -/
def fields (vf : V ≤ 2^w) (cf : C ≤ 2^b) (portHost : Fin n → ℕ) (portBits : Fin n → ℕ) :
    Fields V E n C w b w (Wires Move q d V E w b) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb cf
  owner i j := .inl (.inr (i,j))
  ptr
    | .inl (.inl i),j => routed (.inr (.inr (.inr (i,.inr (true,j)))))
    | .inl (.inr i),j => routed (.inr (.inr (.inr (i,.inr (false,j)))))
    | .inr i,j => .inr ((portHost i).testBit (w-1-j.val))
  edgeWidth i j := routed (.inr (.inr (.inr (i,.inl j))))
  auxWidth i j := .inl (.inl (.inr (i,j)))
  portWidth i j := .inr ((portBits i).testBit (w-1-j.val))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Diagonal.ExternalSew Diagonal.CellEntries
open Epoch.Round VPVNP.VerifierNetwork
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ} {e : PaidIdentity K D m}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)
variable {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
variable (codec : Codec F.system G) (step : Steps k b W G)

/-- A property of both the physical output words and the complete private
program family installed at this particular state. -/
abbrev PrivateOutput (view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n))
    (W : ℕ → Type) := ∀ n (a : A n), Site.Programs (view n a).pack.layout → (W n → Bool) → Prop

variable (read : PrivateOutput view W)

/-- Restrict the installed initial bank to one child of the current parallel
leaf collection, keeping the exact width transport used by the private replay. -/
noncomputable def privateChild {n : ℕ} (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun t => (view 0 t).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n (a j)).layout :=
  let children := fun i : Fin k => (parallelLeaves (fun t => (view 0 t).pack) n (a i)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

variable {σ : Type} [Fintype σ] (x : σ → Bool)

/-- Leaf widths are supplied by the actual initial-bank circuits. -/
def PrivateLeaves : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun t => (view 0 t).pack) n a).layout →
    Leaves k (Frame σ (W 0)) n → Prop
  | 0, a, initial, f => read 0 a (fun v => (initial v).castWidth (incoming_instances _ _)) (f.eval x)
  | n+1, a, initial, fs => ∀ j, PrivateLeaves n (a j) (privateChild a initial j) (fs j)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPrivateReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited Epoch.Round Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {I P K : Type} [Fintype I] [Fintype P] [Field K]
  {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

variable (good : ∀ n (x : A n), Site.Programs (view n x).pack.layout → Prop)

/-- Restriction of the actual initial parallel bank to one group of its leaves,
including the physical incidence-width identification. -/
noncomputable def subInitial (n : ℕ) (a : Leaves k (A 0) (n+1))
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) (n+1) a).layout) (j : Fin k) :
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout :=
  let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
  fun v => (initial ⟨j,v⟩).castWidth ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j v))

/-- Base condition on the original leaves of the supplied parallel tape. -/
def LeavesWithin : (n : ℕ) → (a : Leaves k (A 0) n) →
    Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout → Prop
  | 0, a, initial => good 0 a (fun v => (initial v).castWidth (incoming_instances _ _))
  | n+1, a, initial => ∀ j, LeavesWithin n (a j) (subInitial (view := view) n a initial j)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedProfile
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Evaluator Crossing BorderVNP.Epoch BorderVNP.Epoch.Round
open Cover Shortening Packing Catalog Adaptive PublicCapacity DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
    [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
    {good : ∀ t, State S start P bits shape W t → Prop}
    {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ} (M : Machine deep good V w)

variable {X : Type*} [Fintype X] {reserve o b rw : ℕ}
variable (leaf : Admissible good 0) (bottom : VerifierNetwork.Frame X (W 0)) (x : X → Bool)
variable (initial : bottom.eval x = leaf.val.words)
variable (widths : ℕ → ℕ) (order : ∀ j, Guess S start w j ≃ Fin (widths j))
variable (fits : broadcastWidth (fan S) widths T ≤ reserve)

/-- The forward map writes the actual chronological bits. The bounded verifier
gives the cardinality of its accepted bank, so injectivity of those concrete
words makes the encoding onto as well. -/
noncomputable def checkedBits : (packHistory leaf M.epoch T).Index ≃
    {g : Slot (fan S) (Guess S start w) T → Bool //
      flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true} := by
  let write := fun q : (packHistory leaf M.epoch T).Index =>
    (⟨M.packBits leaf T le_rfl q, (M.packBits_correct leaf bottom x initial T le_rfl q).1⟩ :
      {g // flag M.steps T le_rfl (repeatLeaf (fan S) bottom T) x g = true})
  apply Equiv.ofBijective write
  exact (Fintype.bijective_iff_injective_and_card write).mpr
    ⟨fun _ _ eq => M.packBits_injective leaf T le_rfl (congrArg Subtype.val eq),
      Fintype.card_congr (acceptedOuterBounded M.epoch (fun _ _ => True) M.closed ⟨leaf,trivial⟩
        M.profileCodec (represents (good := good)) M.steps M.profileCorrect bottom x initial)⟩

/-- The finite reserved profile word of each original history of the actual calibrated epochs. -/
noncomputable def nativeCode : (packHistory leaf M.epoch T).Index ≃
    {profile : Fin reserve → Bool // validProfile (broadcastOrder (fan S) widths order T) fits
      (fun q => (compile M.steps T le_rfl (repeatLeaf (fan S) bottom T)).eval (Sum.elim x q) (.inr ()) = true) profile} :=
  acceptedBroadcastOfEquiv _ fits _ (M.checkedBits leaf bottom x initial)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Machine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRetainedEmitter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Crossing Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Z H Γ A : Type*} [Fintype Z] [Fintype H] [Fintype Γ] [Fintype A]
variable {s m n C d k w J P o u v : ℕ}

/-- Lift a field computation by wiring all its primary inputs to the first
part of the common terminal bus. This adds no gates. -/
noncomputable def lift (f : Frame Z A) : Frame (Z ⊕ H) A := f.subst (Frame.initial Sum.inl)

@[simp] theorem lift_size (f : Frame Z A) : (lift (H := H) f).size = f.size := by simp [lift]

@[simp] theorem lift_eval (f : Frame Z A) (z : Z → Bool) (h : H → Bool) (i : A) :
    (lift f).eval (Sum.elim z h) i = f.eval z i := by
  have eqn : (Frame.initial (Sum.inl : Z → Z ⊕ H)).eval (Sum.elim z h) = z := by funext j; simp
  simp only [lift,Frame.subst_eval,eqn]

/-- Hold only the additional pins fixed in the evaluation lemma. The emitted
program itself always reads them from its actual separately retained tape. -/
noncomputable def atExtra (f : Frame (Z ⊕ H) A) (h : H → Bool) : Frame Z A :=
  f.subst ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h)))

@[simp] theorem atExtra_eval (f : Frame (Z ⊕ H) A) (h : H → Bool) (z : Z → Bool) (i : A) :
    (atExtra f h).eval z i = f.eval (Sum.elim z h) i := by
  have eqn : ((Frame.initial (id : Z → Z)).step (Sum.elim StatementCircuit.Expr.input (StatementCircuit.Expr.const ∘ h))).eval z = Sum.elim z h := by
    funext p; cases p <;> simp [StatementCircuit.Expr.eval]
  simp only [atExtra,Frame.subst_eval,eqn]

/-- Insert control words as aliases of the two shared constant input wires.
The packet's gate table does not depend on any chosen control address. -/
noncomputable def joinedControls (controls : Fin v → Fin (2^w))
    (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) : Frame ((Z ⊕ Bool) ⊕ H) (Outputs (v+o) w) :=
  packet.withInput.select (Sum.elim (fun p => Fin.addCases
    (fun i => Sum.inl (.inl (.inr ((ParseBatchCounts.numberWords w).symm (controls i) p.2))))
    (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem joinedControls_first (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (z : Z ⊕ Bool → Bool) (h : H → Bool) (i : Fin v) (j : Fin w) :
    (joinedControls controls packet).eval (Sum.elim z h) (.inl (i.castAdd o,j)) = (controlWords controls).eval z (i,j) := by
  simp [joinedControls,controlWords]

@[simp] theorem joinedControls_rest (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) (i : Fin o) (j : Fin w) :
    (joinedControls controls packet).eval x (.inl (Fin.natAdd v i,j)) = packet.eval x (.inl (i,j)) := by simp [joinedControls]

@[simp] theorem joinedControls_valid (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w))
    (x : (Z ⊕ Bool) ⊕ H → Bool) :
    (joinedControls controls packet).eval x (.inr ()) = packet.eval x (.inr ()) := by simp [joinedControls]

/-- Public addresses and the length-only control words precede the joined
private packet. The packet can read both current fields and retained rows. -/
noncomputable def privateControls (F : Fields s m n C d k w (Z ⊕ Bool)) (old : Fin J → Fin s)
    (controls : Fin v → Fin (2^w)) (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) :
    Frame ((Z ⊕ Bool) ⊕ H) (Outputs ((C+(J+C))+(v+o)) w) :=
  GeometryOutput.prepend (lift (privateViews F old)) (joinedControls controls packet)

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame Γ Z) (keep : Frame Γ H)

/-- One fixed native emitter on the original branch. The retained program is
compiled once alongside the terminal fields, before all numeric outputs are selected. -/
noncomputable def emitter : Frame Γ (Fin (m*3+(RoutingOutputs.count m C J P+o)) × Fin w) :=
  let f := GeometryOutput.prepend (lift (CableTriples.frame F hk le_rfl))
    (GeometryOutput.prepend (lift (tail F hk old ports)) rest)
  (f.select Sum.inl).subst (parallelFrame src keep)

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingDemandHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction.ProcessorSlots Packing Packing.RoutingOutputs DiagonalResidueRAM

/-- Install the first free workspace address as the demand-table base in ordinary operand nine. -/
def withDemandBase {W : ℕ} (other : Arg → Word W) (base : ℕ) : Arg → Word W :=
  Function.update other 9 (word W base)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRetainedReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open Packing Packing.CellAddressCircuit Packing.RoutingOutputs GeometryFrameEncoding VPVNP.VerifierNetwork
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM ParseBatchSort

variable {X Y V Z H : Type*} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
variable {s m n C d k w J P o W active reserve v : ℕ}

variable (F : Fields s m n C d k w Z) (hk : k≤w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
variable (rest : Frame (Z ⊕ H) (Outputs o w)) (src : Frame ((X ⊕ Fin reserve) ⊕ V) Z) (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H)

/-- The fixed profile interpretation on the real public input and its checked
terminal output pins. -/
noncomputable def branch (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
    (x : X → Bool) (word : Fin reserve → Bool) : ((X ⊕ Fin reserve) ⊕ V) → Bool :=
  Sum.elim (Sum.elim x word) (fun j => history.eval (Sum.elim x (readProfile order fit word)) (.inl j))

variable (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (word : Fin reserve → Bool)

variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {bank after : Bank W} {mem result : Memory W}
variable {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}

/-- First RAM word of the actual packet output, following the fixed routing,
private-view and control words. -/
def packetBase (origin m C J P v : ℕ) := controlsBase origin m C J P+v

variable (B : Fields s m n C d k w (Z ⊕ Bool)) (controls : Fin v → Fin (2^w))
variable (packet : Frame ((Z ⊕ Bool) ⊕ H) (Outputs o w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a k w d t q : ℕ} {R B U V E σ A : Type}

/-- Physical table for one real final site's cell, bit start, and merged box start. -/
abbrev Column (k w : ℕ) := Fin k ⊕ (Bool × Fin w)

/-- Static pin selections on the actual joined public upstream frame. -/
structure Access (R B U V E σ : Type) (a d t k w : ℕ) where
  /-- The saved numeric records and owner flags of the historical site program. -/
  history : Pins R B d → σ
  /-- The final absolute incidence record bus. -/
  binding : Pins U V t → σ
  /-- The final cell, bit start, and box start of each stable site ID. -/
  table : Fin a → Column k w → σ
  /-- The shared private-size, report-address, and original-site pointer words. -/
  field : E × Fin w → σ
  /-- The validity bit propagated to the packet frame. -/
  valid : σ
  /-- One shared false wire for zero extension and empty field slots. -/
  zero : σ

/-- Copy a narrower big-endian word onto the suffix of a wider bus. -/
def widen {s z : ℕ} (h : s≤z) (f : Fin s → Expr σ) : Fin z → Expr σ :=
  fun j => prepend (fun _ : Fin (z-s) => .const false) f (j.cast (by omega))

variable (A₀ : Access R B U V E σ a d t k w) (hd : d≤q) (ht : t≤q) (room : a<2^q)

/-- Disabled row slots use the separate hole anchor. All original numeric owner
bits are forwarded, independently of how many old pieces share their site. -/
noncomputable def request : Slot a R U → Fin q → Expr σ
  | .inl i => fixed ⟨i.val,i.isLt.trans room⟩
  | .inr none => fixed ⟨a,room⟩
  | .inr (some (.inl r)) => fun j => mux (.input (A₀.history (.inl (r,.inl ()))))
      (widen hd (fun b => .input (A₀.history (.inl (r,.inr b)))) j) (fixed ⟨a,room⟩ j)
  | .inr (some (.inr u)) => fun j => mux (.input (A₀.binding (.inl (u,.inl ()))))
      (widen ht (fun b => .input (A₀.binding (.inl (u,.inr b)))) j) (fixed ⟨a,room⟩ j)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryLookup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchCounts PackedHistogram VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a C k w d t q : ℕ} {R B U V E σ : Type} [Fintype σ]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)

noncomputable def columnID (k w : ℕ) : Column k w ≃ Fin (k+2*w) :=
  Fintype.equivOfCardEq (by simp [Column])

def siteID : Fin (a+1) ↪ Fin (2^q) := ⟨fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt room)⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (2^q) => z.val) h)⟩

noncomputable def table (i : Fin (a+1)) (j : Fin (k+2*w)) : Expr σ :=
  let col := (columnID k w).symm j
  if h : i.val<a then .input (A₀.table ⟨i.val,h⟩ col) else col.elim (fixed ⟨C,croom⟩) (fun _ => .const false)

/-- One query per physical roster slot, shared by both offset fields and the
cell key. The extra table address has the skipped cell key and zero offsets. -/
noncomputable def sites : Frame σ (Fin (roster a S L).length × Column k w) :=
  let f := PackedLookup.lookup (layout (Fin (a+1)) (Fin (roster a S L).length)) (siteID room)
    (table A₀ croom) (fun i => request A₀ hd ht room ((roster a S L).get i))
  f.select fun z => (z.1,columnID k w z.2)

/-- Packed numeric address of an enabled owner or the sentinel. -/
def siteKey (r : Option (Fin a)) : Fin (a+1) := r.elim (Fin.last a) Fin.castSucc

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryLiteralFits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open CellSparse CellSparse.Packet Packing.Inherited FrozenTape LiveWords SiteWords

variable {a C cap w d t : ℕ} {R B U V E Orig : Type}

def scalarBound {A : Type} (w : ℕ) : Atom A C → Prop
  | .literal n => n<2^w
  | _ => True

namespace History

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

end History
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieNatural
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses

open scoped Classical

theorem start_congr {A B : Type*} (i : Fintype A) (j : Fintype B) (f : A ≃ B)
    (a : A ↪ ℕ) (b : B ↪ ℕ) (u : A → ℕ) (v : B → ℕ)
    (rows : ∀ z, a z = b (f z)) (widths : ∀ z, u z = v (f z)) (z : A) :
    @CellSlabs.start _ i a u z = @CellSlabs.start _ j b v (f z) := by
  let _ := i
  let _ := j
  unfold CellSlabs.start
  apply Fintype.sum_equiv f
  intro t
  rw [rows t,rows z,widths t]

variable {D s m np C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (c : Fin C)
local notation3 (prettyPrint := false) "key" => fun v => (cell v).val

def inside : N.InsideEdge key c.val ≃ N.InsideEdge cell c :=
  Equiv.subtypeEquivRight fun _ => by simp only [Fin.val_inj]

def boundary : Boundary N key c.val ≃ Boundary N cell c where
  toFun e := ⟨⟨e.val.val,fun h => e.val.property (congrArg Fin.val h)⟩,
    e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
  invFun e := ⟨⟨e.val.val,fun h => e.val.property (Fin.ext h)⟩,
    e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def supplied : Supplied N key c.val ≃ Supplied N cell c :=
  Equiv.sumCongr (boundary N cell c) (Equiv.subtypeEquivRight fun _ => Fin.val_inj)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin np) (state : N.Site → Site)
local notation3 (prettyPrint := false) "size" => fun u => (state u).size

theorem site (v : {v : N.Site // cell v = c}) :
    siteBase N key c.val siteID size ⟨v.val,congrArg Fin.val v.property⟩ = siteBase N cell c siteID size v := by
  let eqv : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v = c} :=
    Equiv.subtypeEquivRight fun _ => Fin.val_inj
  apply congrArg₂ Nat.add (FinalReports.bank_sizes N cell state c).1
  apply @start_congr _ _ _ _ eqv <;> intro _ <;> rfl

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieSewn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening Shortening.PublicCapacity Cover Cover.AddressCircuit PackedHistoryCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

/-- Fixed pin of each occupied endpoint of the combined terminal cable table. -/
def sewnPresent {old : ℕ} {σ : Type*} (p : Params) (occupied : Fin old → σ) (i : Fin (old+p.slots)) : σ ⊕ Bool :=
  (finSumFinEquiv.symm i).elim (fun j => .inl (occupied j)) (fun j => .inr (p.record j).live)

/-- Pin of the cable occupancy returned by the actual retained route computation. -/
def routePresent {q d V E w b : ℕ} {Move : Type*} (i : Fin E) : TerminalCells.Wires Move q d V E w b :=
  OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.routed (.inl (i,.inl ()))

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieTerminal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity CellAddresses CellAddressCircuit CellAddressPhysical
open ParseBatchSort VPVNP.VerifierNetwork FrozenTape

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s.sites s.edges np C d k w σ)
    (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool)

/-- Work is recovered directly from the already exported full staging extent. -/
noncomputable def workFrame := Classical.choose (recover F)

/-- The newly exposed endpoint work words lie immediately alongside the original geometry. -/
def recoveredPins (i : Fin s.sites) (j : Fin w) : σ ⊕ (Fin s.sites × Fin w) := .inr (i,j)

/-- Uniform final sparse binding tape computed from the actual terminal geometry. -/
noncomputable def terminalTape :=
  (codeTape (retained F) recoveredPins (Sum.inl ∘ occupied) portUsed).subst (workFrame F).withInput

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
    (x : σ → Bool) (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c < 2^w)
    (hin : ∀ v, (state v).incoming = incoming N v) (one : 1 < 2^w)
    (live : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
    (used : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistorySource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited FrozenTape ParseBatchSort ParseBatchLookup ParseBatchCounts PackedHistogram
open VPVNP.VerifierNetwork LiveWords

variable {σ : Type}

def extend {z s : ℕ} (h : s≤z) (zero : σ) (f : Fin s → σ) (j : Fin z) : σ :=
  prepend (fun _ : Fin (z-s) => zero) f (j.cast (by omega))

variable {a C cap k w d t q : ℕ} {R B U V E : Type} [Fintype σ] [Fintype E]
variable (S : Schema R B) (L : Schema U V) (A₀ : Access R B U V E σ a d t k w)
variable (hd : d≤q) (ht : t≤q) (room : a<2^q) (croom : C<2^k)
variable (hs : ∀ r, S.width r ≤ w) (hl : ∀ u, L.width u ≤ w)

def oneScalar {T X : Type} {m : ℕ} (f : Pins T X m → σ) (zero : σ) (schema : Schema T X)
    (bound : ∀ r, schema.width r ≤ w) (r : T) (j : Fin cap) : Fin w → σ :=
  if h : j.val < (schema.tags r).length then extend (bound r) zero (fun b => f (.inr (schema.pin r ⟨j.val,h⟩ b)))
  else fun _ => zero

def scalarPin (row : Slot a R U) (j : Fin cap) : Fin w → σ :=
  match row with
  | .inr (some (.inl r)) => oneScalar A₀.history A₀.zero S hs r j
  | .inr (some (.inr u)) => oneScalar A₀.binding A₀.zero L hl u j
  | _ => fun _ => A₀.zero

def selectPin : Base (roster a S L).length k w E (Field cap) → σ ⊕ (Fin (roster a S L).length × Column k w)
  | .inl (.inl (i,j)) => .inr (i,.inl j)
  | .inl (.inr (.inl ej)) => .inl (A₀.field ej)
  | .inl (.inr (.inr ())) => .inl A₀.valid
  | .inr (i,.inl b,j) => .inr (i,.inr (b,j))
  | .inr (i,.inr f,j) => .inl (scalarPin S L A₀ hs hl ((roster a S L).get i) f j)

/-- Every frozen scalar, including zero extension and unused scalar pins, is
selected from existing wires. The one batched site lookup is the only gate cost. -/
noncomputable def source : Frame σ (Base (roster a S L).length k w E (Field cap)) :=
  (sites S L A₀ hd ht room croom).withInput.select (selectPin S L A₀ hs hl)

/-- The public anchor bus used by the stable site sort. -/
noncomputable def anchors : Frame σ (Fin (roster a S L).length × Fin q) :=
  (Frame.initial (id : σ → σ)).step fun z => request A₀ hd ht room ((roster a S L).get z.1) z.2

variable (x : σ → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
variable (old : ∀ r ∈ S.rows, x (A₀.history (.inl (r,.inl ()))) = true → owner (x ∘ A₀.history) r < a)
variable (last : ∀ u ∈ L.rows, x (A₀.binding (.inl (u,.inl ()))) = true → owner (x ∘ A₀.binding) u < a)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)

variable {x : σ → Bool}

variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

/-- The nine physical scalar fields and their relocation roles, in native packet order. -/
noncomputable def markedFields (f : Frame σ (Row s.edges np extra × Layer.Output d' w)) (x : σ → Bool)
    (r : Row s.edges np extra) :=
  List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j))))))

/-- Read the actual per-site section of complete commands from a frozen subdivision frame. -/
noncomputable def atSite (f : Frame σ (Row s.edges np extra × Layer.Output d' w)) (x : σ → Bool) (key : ℕ) :=
  (selected (fun r => f.eval x (r,.inl ()) && decide (value (fun j => f.eval x (r,.inr (.inl j))) = key))).map
    (markedFields f x)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSubdivisionTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 (prettyPrint := false) "G" => N.subdivide route
local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool}

variable (prior : N.Site → Site)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).size)

open FrozenTape

/-- Intrinsic commands contributed by this stage, excluding the stored earlier layers. -/
noncomputable def addedRecords : (G).Site → List CellSparse.Record
  | .inl v => (cuts N route v old.edge (rows).edge portID).map (Slice.record (prior v))
  | .inr j => [relayRecord N route (rows).edge portID j]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedPrivateFieldRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing Inherited PublicCapacity EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

variable {S} {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {w np : ℕ} (C : Compiled bits deep budget cap w) (leaf : P ↪ Fin np)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)

/-- The actual site/cable/port metadata used by the complete selected machine's private tapes. -/
noncomputable def Compiled.privateSiteRows (t : ℕ) (ht : t<T) : (C.machine t ht).F.SiteRows :=
  (C.atLevel t ht).program.privateSiteRows (privatePorts S leaf t) (seeds t)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.TerminalTable

open Crossing Packing CellAddressCircuit CellAddresses Inherited FrozenTape CellSparse CellSparse.Packet
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

include F in
omit [Fintype σ] in
theorem cellRoom : C ≤ 2^k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective F.cells F.cells.injective

def decoded (v : ℕ) : ℕ := ∑ c : Fin C, if (F.cells c).val=v then c.val else 0

omit [Fintype σ] in
theorem decoded_at (c : Fin C) : decoded F (F.cells c).val = c.val := by
  classical
  simp [decoded,Fin.val_inj,F.cells.injective.eq_iff]

omit [Fintype σ] in
theorem decoded_small (cpos : 0<C) (v : ℕ) : decoded F v < C := by
  by_cases valid : ∃ c, (F.cells c).val=v
  · obtain ⟨c,rfl⟩ := valid
    exact (decoded_at F c) ▸ c.isLt
  · have miss (c : Fin C) : (F.cells c).val≠v := fun h => valid ⟨c,h⟩
    simpa [decoded,miss] using cpos

/-- Finite cell of every raw padded site key. Missing cell codes decode to zero. -/
def cell (cpos : 0<C) (x : σ → Bool) (i : Fin a) : Fin C :=
  ⟨decoded F (value (x ∘ F.owner i)),decoded_small F cpos _⟩

/-- Decode all site rows by querying the public cell-code directory once. -/
noncomputable def owners : Frame σ (Fin a × Fin k) :=
  queries (layout (Fin C) (Fin a)) (fun c => fixed (F.cells c))
    (fun c => fixed (c.castLE (cellRoom F))) (fun i j => .input (F.owner i j))

noncomputable def counts (boxes : Fin a → List (Source.Box Orig)) :
    Frame (Fin a × Fin k) (BankBoxOrdinal.Input a k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (ij.1,j))
    (fixed (Fin.ofNat (2^w) (boxes ij.1).length))

noncomputable def boxBank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ ((Fin a × Fin k) ⊕ (Fin a × Fin w)) :=
  (((BankBoxOrdinal.frame a k w).subst (counts boxes)).withInput).subst (owners F)

/-- Shared output bank for physical addresses, decoded owner keys and box ordinals. -/
abbrev Outputs (a m n C k w : ℕ) :=
  (CellAddressViews.View a m n C × Fin w) ⊕ ((Fin a × Fin k) ⊕ (Fin a × Fin w))

/-- Evaluate the actual address-view frame and the box-prefix frame from the same
terminal input. The address, port, and region views survive for downstream users. -/
noncomputable def bank (boxes : Fin a → List (Source.Box Orig)) :
    Frame σ (Outputs a m n C k w) := parallelFrame (CellAddressViews.frame F) (boxBank F boxes)

/-- Physical pin selection used as the table field of the history's native access. -/
def pin (i : Fin a) : Column k w → Outputs a m n C k w
  | .inl j => .inr (.inl (i,j))
  | .inr (false,j) => .inl (.inr (.inl i),j)
  | .inr (true,j) => .inr (.inr (i,j))

variable (boxes : Fin a → List (Source.Box Orig))

/-- Actual bit-start operand of any table row, including the zero-width padded rows. -/
noncomputable def bitStart (x : σ → Bool) (i : Fin a) :=
  value (fun j => (CellAddressViews.frame F).eval x (.inr (.inl i),j))

/-- The merged box prefix of the actual static one-copy tables at the decoded cell keys. -/
def boxStart (cpos : 0<C) (x : σ → Bool) (i : Fin a) :=
  BankBoxOrdinal.base (fun j => (cell F cpos x j).val) (fun j => (boxes j).length) i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (actual : N.Site → Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable (state : N.Site → Site) {x : σ → Bool}

end CellPacketGeometry.History.Native.TerminalTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOpaqueSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited.FrozenTape CellAddressCircuit CellAddresses
open PackedHistogram ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork RoutingISA
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {J C k w : ℕ} {σ A : Type*} [Fintype σ] [Fintype A]

noncomputable def arithmetic (op : Word.Op) (arg : A → Fin w ⊕ Fin w → Expr σ) : Frame σ (A × Fin w) :=
  (Frame.initial id).step fun ij => plugExpr (arg ij.1) (OAI.Computability.BorderVNP.Packing.Word.formula w op ij.2)

/-- Raw terminal key per original entry and the two public region markers per cell. -/
abbrev Input (J C k w : ℕ) := (Fin J × Fin k) ⊕ (Fin C × Bool × Fin w)

def marker (c : Fin C) : Fin w ⊕ Fin w → Expr (Input J C k w)
  | .inl j => .input (.inr (c,true,j))
  | .inr j => .input (.inr (c,false,j))

noncomputable def cellArg (base : Fin C → ℕ) (c : Fin C) : Fin w ⊕ Fin w → Expr (Fin C × Fin w)
  | .inl j => fixed (Fin.ofNat (2^w) (base c)) j
  | .inr j => .input (c,j)

noncomputable def starts (base : Fin C → ℕ) : Frame (Input J C k w) (Fin C × Fin w) :=
  (arithmetic .add (cellArg base)).subst (arithmetic .sub marker)

noncomputable def weights (desc : ℕ) : Frame (Input J C k w) (BankBoxOrdinal.Input J k w) :=
  (Frame.initial id).step fun ij => ij.2.elim (fun j => .input (.inl (ij.1,j))) (fixed (Fin.ofNat (2^w) desc))

noncomputable def rank (desc : ℕ) : Frame (Input J C k w) (Fin J × Fin w) :=
  (BankBoxOrdinal.frame J k w).subst (weights desc)

abbrev Pins (J C k w : ℕ) := Input J C k w ⊕ (Fin C × Fin w)

def request (i : Fin J) (j : Fin k) : Expr (Pins J C k w) := .input (.inl (.inl (i,j)))
def payload (c : Fin C) (j : Fin w) : Expr (Pins J C k w) := .input (.inr (c,j))

noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) : Frame (Pins J C k w) (Fin J × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (Fin J)) codes payload request

def lastArg (i : Fin J) : Fin w ⊕ Fin w → Expr ((Fin J × Fin w) ⊕ (Fin J × Fin w))
  | .inl j => .input (.inl (i,j))
  | .inr j => .input (.inr (i,j))

/-- Batched absolute opaque-pointer column. The cell bases include the fixed gap. -/
noncomputable def frame (codes : Fin C ↪ Fin (2^k)) (base : Fin C → ℕ) (desc : ℕ) :
    Frame (Input J C k w) (Fin J × Fin w) :=
  (arithmetic .add lastArg).subst (parallelFrame ((fetch codes).subst (starts base).withInput) (rank desc))

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveHeaderSyntax
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM Cube.Physical Cube.DeclarationBits

namespace PositiveFields

variable {reserve axes groups cap teams dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- The actual row-major fields fed to the tally bit decoder. -/
def tallyWords (p : Fields) := splitFields tally (teams*dim) (List.ofFn p.subtotals)

end PositiveFields
end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing Inherited CellAddressCircuit Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

/-- Cable and port pointers on both sides of exterior sewing, evaluated on one actual
Boolean assignment. The incidence counts bound every singleton prefix sum. -/
structure FieldReads {D s m n C d k w : ℕ} {A P σ : Type} [Fintype A] {bits : A → ℕ}
    (L : Network D A bits) (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
    (F : Fields s m n C d k w σ) (name : ℕ → ℕ → ℕ) (present : Fin m → σ) (word : σ ⊕ Bool → Bool)
    (extent : L.Site → ℕ) : Prop where
  /-- The constant false input of the combined source. -/
  zero : word (.inr false) = false
  /-- Genuine physical pointers and widths before sewing. -/
  before : Views.EndpointData L F siteID edgeID portID (word ∘ Sum.inl)
  /-- Genuine physical pointers and widths after sewing. -/
  after : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name) siteID (mergedEdges p hp edgeID)
    finProdFinEquiv.toEmbedding word
  /-- All original incidence ranges fit in the selected word width. -/
  oldRoom : ∀ v, incoming L v < 2^w
  /-- All final incidence ranges fit in the selected word width. -/
  newRoom : ∀ v, incoming (finalLayout p hosts) v < 2^w
  /-- The whole old private site extent occupies the retained prefix of its new staging bank. -/
  retained : ∀ v, ParseBatchSort.value ((word ∘ Sum.inl) ∘ F.auxWidth (siteID v)) = extent v
  /-- The full post-sewing extent fits the same word width. -/
  stagedRoom : ∀ v, extent v + incoming (finalLayout p hosts) v < 2^w
  /-- A retained physical cable occupies exactly its original stable row. -/
  occupied : ∀ i, word (.inl (present i)) = true ↔ i ∈ Set.range edgeID

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISASignedTaskArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyAllocation

/-- The exact 37 natural values emitted as constant geometry output columns. -/
noncomputable def Layout.controls (l : Layout) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let core : ℕ → ℕ
    | 0 => l.p.sorted | 1 => l.p.padded | 2 => l.p.stops
    | 3 => t.scratch | 4 => t.bursts | 5 => t.scratchStride | 6 => t.burstStride
    | 8 => l.p.privateGap | 9 => l.cube.cellBank | 10 => l.cube.cellStride
    | 20 => l.p.bundlePayload | 21 => l.p.bundleInverse | _ => 0
  l.fragments.controls (l.after.controls l.p.siteWidth l.p.bodyCap (l.before.controls core))

/-- Initial tally fields. The operand and vertex counts are subsequently set
by the native cell, cube and sparse suffix scans. -/
noncomputable def Layout.reportFields (l : Layout) (raw team subtotalWidth : ℕ) (old : ℕ → ℕ) : ℕ → ℕ :=
  let t := l.tasks 0 0 0 0
  let base : ℕ → ℕ
    | 33 => l.dim | 35 => 0 | 36 => raw | 38 => l.cube.teams | 39 => team | 40 => subtotalWidth
    | 46 => 0 | 89 => t.tasks | 90 => 0 | 95 => l.p.parameters | i => old i
  l.after.frameFields base

/-- True extended literal words for all lookup, receiving-cell, and tally
scalars, preserving the independently placed geometry and static cube header. -/
noncomputable def Layout.extension {w : ℕ} (l : Layout) (raw team subtotalWidth : ℕ)
    (old : Fin 81 → Word w) (j : Fin 81) : Word w :=
  let cube := l.cube.extension old
  let previous : ℕ → ℕ := fun k ↦ (cube ⟨min (k-31) 80,by omega⟩).val
  TeamTapeInputEmit.word w (l.reportFields raw team subtotalWidth previous (31+j.val))

/-- Ordinary operand entries 15 and 16 designate the true call and count
words while the existing contiguous routing-address operands are supplied
from the same cube arena. -/
noncomputable def Layout.bootOperand (l : Layout) (frame : ℕ) : ℕ → Option ℕ
  | 15 => some l.before.limit
  | 16 => some l.cube.cells
  | i => l.cube.bootOperand frame i

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePinnedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

/-- The five scheduler pointers supplied by the fixed scalar bank. The count is produced later by the two writers. -/
structure TablePointers (tab : TableLayout) (mem : ℕ → ℕ) : Prop where
  records : mem (tab.frame+12) = tab.records
  widths : mem (tab.frame+16) = tab.widths
  offsets : mem (tab.frame+17) = tab.offsets
  used : mem (tab.frame+18) = tab.used
  ordinals : mem (tab.frame+20) = tab.ordinals

/-- Install the routing and task operands in the caller's public bank. The geometry and packet
encoders subsequently supply their own ordinary fields. -/
noncomputable def _root_.OAI.Computability.BorderVNP.RoutingISA.SignedTaskArena.Layout.routeBank {w : ℕ} (l : SignedTaskArena.Layout)
    (frame : ℕ) (other : Arg → Word w) (j : Arg) : Word w :=
  (l.bootOperand frame j.val).elim (other j) (TeamTapeInputEmit.word w)

variable {w : ℕ}

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalAugmentedPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal

open Packing.Inherited FrozenTape VPVNP.VerifierNetwork

variable {X G Geo : Type} [Fintype X] [Fintype G] [Fintype Geo] {a w d active reserve : ℕ}
variable (S : Format)

local notation "allInputs" => ((X ⊕ Fin reserve) ⊕ S.Output Geo a w d)

/-- Retain the full terminal state for post-sewing work and history adapters. -/
noncomputable def saved : Frame allInputs (S.Output Geo a w d) := Frame.initial Sum.inr

@[simp] theorem saved_size : (saved (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size=0 := rfl

/-- Select a terminal route or geometry bit from the saved full outer program. -/
noncomputable def route : Frame allInputs Geo := Frame.initial fun i => .inr (.inl (.inl i))

/-- The width used by the address/export stage. The false column is the true
private work width and the true column is the installed full site extent. -/
noncomputable def width (extent : Bool) : Frame allInputs (Fin a × Fin w) := Frame.initial fun z => .inr (.inl (.inr (z.1,extent,z.2)))

/-- Every frozen enable, owner and scalar field comes from the very same saved
terminal history. No additional evaluation of the chronological tree is needed. -/
noncomputable def history : Frame allInputs (Pins S.Rows S.Payload d) := Frame.initial fun z => .inr (.inr z)

@[simp] theorem route_size : (route (X := X) (a := a) (w := w) (d := d) (reserve := reserve) S (Geo := Geo)).size = 0 := rfl
@[simp] theorem width_size (b : Bool) : (width (X := X) (Geo := Geo) (d := d) (reserve := reserve) (a := a) (w := w) S b).size = 0 := rfl
@[simp] theorem history_size : (history (X := X) (Geo := Geo) (a := a) (w := w) (d := d) (reserve := reserve) S).size = 0 := rfl

variable (aug : Frame (X ⊕ G) ((S.Output Geo a w d) ⊕ Unit)) (ord : G ≃ Fin active) (fit : active≤reserve)
variable (x : X → Bool) (raw : Fin reserve → Bool)

end PackedHistoryCircuit.Retained.Terminal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

def oldWire : σ ⊕ Bool → StagedWires σ s w := Sum.map Sum.inl id

/-- One evaluation of the sewn routing source followed by the shared
per-site incidence scan. The constant wires remain available for controls. -/
noncomputable def stagedSource : Frame Γ (StagedWires σ s w) :=
  (((sewnExtent F (Frame.initial (id : σ ⊕ Bool → _))).withInput).select
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr))).subst src

theorem staged_old (x : Γ → Bool) (z : σ ⊕ Bool) :
    (stagedSource F src).eval x (oldWire z) = src.eval x z := by
  cases z <;> simp [oldWire,stagedSource]

/-- Only the staging column is changed. All remaining columns refer to the
real previous fields, including the updated exterior edges and attachments. -/
def stagedFields : Fields s m n C d k w (StagedWires σ s w) where
  sites := F.sites
  cells := F.cells
  owner i := oldWire ∘ F.owner i
  ptr e := oldWire ∘ F.ptr e
  edgeWidth i := oldWire ∘ F.edgeWidth i
  auxWidth i j := .inl (.inr (i,j))
  portWidth i := oldWire ∘ F.portWidth i

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryOpaqueTerminal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native.OpaqueSlots

open Crossing Packing Packing.Inherited CellAddressCircuit CellAddresses CellSparse.Packet
open ParseBatchSort VPVNP.VerifierNetwork RoutingISA

variable {J a m n C d k w : ℕ} {σ Orig : Type} [Fintype σ] (F : Fields a m n C d k w σ)

def wire (entry : Fin J → Fin a) : Input J C k w → σ ⊕ TerminalTable.Outputs a m n C k w
  | .inl (i,j) => .inl (F.owner (entry i) j)
  | .inr (c,b,j) => .inr (.inl (.inr (.inr (if b then 2 else 1,c)),j))

/-- Pointer producer on the joint input and terminal geometry pins. A caller can
attach it to a shared terminal frame while retaining that frame's other outputs. -/
noncomputable def fromBank (entry : Fin J → Fin a) (arena stride gap desc : ℕ) :
    Frame (σ ⊕ TerminalTable.Outputs a m n C k w) (Fin J × Fin w) :=
  (frame F.cells (fun c => arena+stride*c.val+gap) desc).subst (Frame.initial (wire F entry))

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin m)
variable (portID : P ↪ Fin n) {x : σ → Bool} (physical : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

end CellPacketGeometry.History.Native.OpaqueSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalPositiveHeaderClaims
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.TeamRows DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand)

variable {reserve axes groups cap teams dim tally w : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Numerical contents of the proposed physical subtotal words, including guesses
that a subsequent tally check will reject. -/
def rawCounts (p : Fields) (u : Fin teams) (c : Fin dim) : ℕ :=
  (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).val

variable {blocks b h K s : ℕ}

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrepSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PreparedBins TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 500000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} {G : Wiring teams r time pins link inner n Edge}

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*TeamScales.logWidth r n
local notation "B" => OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)
local notation "O" => Pins S (d+1) B w 0

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    [Fintype Edge] {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "birth" v => W.seedBorn position tag sites edges ports channels groups v copies

/-- The actual private program at each grouped original row, presented in the finite port
enumeration of the outer machine at its initial epoch. -/
noncomputable def seedBirthPrograms (words : O → Bool) :
    Site.Programs (seedState S G d order position copies table words).pack.layout :=
  fun v => Site.Lineage.start (birth v) (incoming_instances (seedBundle G axes d order position copies) v
    (f := Fin.fintype tiles) (g := portFintype (k := fan S) (b := 0) (P := Fin tiles)))

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalStagedHistorySource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork

variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

/-- Read the original geometry and the retained history while the same input
also exposes the newly computed post-sewing site extent. -/
noncomputable def stagedHistory : Frame (StagedWires Z s w ⊕ H) Out :=
  history.subst (Frame.initial (Sum.map OAI.Computability.BorderVNP.PackedHistoryCircuit.TerminalCells.oldWire id))

@[simp] theorem stagedHistory_size :
    (stagedHistory (s:=s) (w:=w) history).size = history.size := by
  simp [stagedHistory]

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end



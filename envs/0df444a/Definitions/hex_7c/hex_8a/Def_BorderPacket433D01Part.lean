-- Prove2me | Definitions.hex_7c.hex_8a.Def_BorderPacket433D01Part
-- name    : BorderPacket433D01Part
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T19:32:12.978486+00:00
-- url     : https://prove2.me/theorems/7c8ae01f-d304-59b7-b309-1ce253d2a2e0
-- title:
--   Memory layout of the signed packet
-- statement:
--   The cell ranges, message headers and routed cube arena specify the allocations and memory references for the transmitted packet. Adapted from OpenAI under Apache 2.0 for Lean 4.33.1.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/RoutingISACubeArena.lean

import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02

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
-- OAI.Computability.BorderVNP.RoutingMessages
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

variable {R : ℕ}

/-- An endpoint of the given physical block. -/
def Incident (u : Fin R) (b : Block R) : Prop := u = b.val.1 ∨ u = b.val.2

variable {Header Pad : Type*}

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Insert one missing team number in an increasing enumeration. -/
def skip (missing i : ℕ) : ℕ := if i < missing then i else i + 1

/-- The tabulated base of the demand interval for `w` in one direction of a
physical block. There is one table entry per ordered triple of teams. -/
def baseOffset (width : Fin R → Fin R → ℕ) (u v w : Fin R) : ℕ :=
  ∑ i : Fin w.val, let y := Fin.castLE w.isLt.le i
    scheduledLength u y v (demand width u y)

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCells
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

omit [Fintype Cell] [DecidableEq Cell] in
theorem bothEnds {v : N.Site} {e : N.Edge} (c : Cell) (hv : cell v = c)
    (he : N.src e = v ∨ N.dst e = v) (same : cell (N.src e) = cell (N.dst e)) :
    cell (N.src e) = c ∧ cell (N.dst e) = c := by
  cases he with
  | inl h => exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  | inr h => exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

variable {R : Type*} [CommSemiring R]

/-- Inside a cell, sum all its private cable words once and read all exposed words at their
public endpoints. Only the tables of the fine vertices lying in this cell are used. -/
noncomputable def cellTables (table : N.Tables R) : (N.cellNetwork cell position).Tables R :=
  fun c boundary x =>
    ∑ localBits : N.InsideAssignment cell c,
    ∏ v : {v : N.Site // cell v = c},
      table v.val (fun e =>
        if same : cell (N.src e.val) = cell (N.dst e.val) then
          localBits ⟨e.val, N.bothEnds cell c v.property e.property same⟩
        else
          boundary ⟨⟨e.val, same⟩, by
            rcases e.property with h | h
            · exact Or.inl ((congrArg cell h).trans v.property)
            · exact Or.inr ((congrArg cell h).trans v.property)⟩)
        (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Sparse output never exceeds the number of candidates. -/
theorem Layout.directory_length_le (d : Layout) (p l : ℕ → ℕ × ℕ) :
    (d.directory p l).length ≤ d.candidates := by
  unfold directory
  simpa only [List.length_map, List.length_range] using List.length_filter_le _ ((List.range d.candidates).map (d.row p l))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewIntervals
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- The `j`th shared bit is located by a single addition to the clipped start. -/
theorem pieceOffset_eq_start_add (hg : 0 < g) (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    (pieceOffset start g c j).val = (pieceBounds start g c).1 + j.val := by
  let next (i : Fin (pieceWidth start g c)) := intervalBit start g c (Fin.cast (pieceWidth_eq_bounds _ _ hg c) i)
  have belongs (i : Fin (pieceWidth start g c)) : next i ∈ pieceOffsets start g c := by
    apply (mem_pieceBounds _ _ hg _ _).mpr
    change (pieceBounds start g c).1 ≤ (pieceBounds start g c).1+i.val ∧
      (pieceBounds start g c).1+i.val < (pieceBounds start g c).2
    have hi := i.isLt
    have he := pieceWidth_eq_bounds start g hg c
    omega
  have mono : StrictMono next := fun _ _ h => Nat.add_lt_add_left h _
  have he := Finset.orderEmbOfFin_unique (s := pieceOffsets start g c) rfl belongs mono
  exact congrArg Fin.val (congrFun he j).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

def score {s M : ℕ} (tag : Fin M → Fin s) (i : Fin M) :=
  (tag i).val*(2*M) + i.val

def bucket {s M : ℕ} (tag : Fin M → Fin s) (site : Fin s) :=
  (List.finRange M).filter fun i => decide (tag i = site)

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySitePrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

variable {A : Type*} {sites : ℕ}

/-- Physical sort key, reserving one site strictly beyond all real site names. -/
def rowKey (raw : List (Fin sites × A)) (i : ℕ) : ℕ :=
  if h : i < raw.length then raw[i].1.val else sites

def placedSite : Option (Fin sites × A) → Fin (sites+1)
  | some z => z.1.castSucc
  | none => Fin.last sites

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataSlabs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open CellSlabs Function
open scoped Classical

namespace DataSlabs

variable {A : Type*} [Fintype A] {cells : ℕ}
variable (cell : A → Fin cells) (row : A ↪ ℕ) (width : A → ℕ)

/-- Physical size of the supplied-data portion of a cell bank. -/
noncomputable def size (c : Fin cells) : ℕ := ∑ t, if cell t = c then width t else 0

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalOriginalRowTree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Crossing Shortening Adaptive

variable {k b D : ℕ} {A : ℕ → Type*} {P : Type} {bits : P → ℕ}
    (S : System k b A)
    (layout : ∀ n, A n → Network D (Port k P n) (width bits k n))
    (cap : ℕ → ℕ) (offset : ℕ → Fin k → ℕ)

/-- The actual physical state at a selected history index. -/
noncomputable def state (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (q : (S.histories n hn a).Index) := (S.layer n).state ((S.histories n hn a).term q)

variable {S layout cap offset}
variable (step : Step S layout cap offset)

variable (S) (read : ∀ n, A n → Port k P n → ℕ) (offset)
    (next : ∀ n (hn : n < b) c (q : (S.choose n hn c).Index) j p,
      read (n+1) ((S.choose n hn c).term q) (j,p) = offset n j + read n (c j) p)

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

/-- One publicly oriented cable or one delivered block of data. -/
inductive Traffic (C : Type*) where
  | cable (src dst : C) (width : ℕ)
  | delivery (recv : C) (width : ℕ)
  deriving DecidableEq

variable {C I : Type*} [DecidableEq C] {z : ℕ}

/-- Number of unit bits in a public record. -/
def Traffic.width : Traffic C → ℕ
  | .cable _ _ w | .delivery _ w => w

/-- Exactly the records whose conditioned contribution can change at this pin. -/
def touches (c : C) : Traffic C → Prop
  | .cable a b _ => a = c ∨ b = c
  | .delivery a _ => a = c

instance (c : C) (r : Traffic C) : Decidable (touches c r) := by
  cases r <;> unfold touches <;> infer_instance

variable [Fintype I]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridRepeat
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

variable {R : Type*} [CommSemiring R]

/-- The one private box reads its table on each cable slice, multiplying the independent
copy factors. The same private table and slice convention are used throughout the bundle. -/
noncomputable def repeatTables (table : N.Tables R) : (N.repeatGrid b).Tables R :=
  fun v a x => ∏ i : Fin b, table v (fun e => Profile.blocks (a e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankIncidenceCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Finset
open scoped Classical

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Unique incident cables and ports with bounded weights fit in the physical
site's charge. The two endpoints of a self-loop are available in that charge. -/
theorem local_incidence_le (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (keep : N.Edge → Prop) (cw : N.Edge → ℕ) (pw : P → ℕ)
    (hc : ∀ c, cw c ≤ recordCost ex (N.width c)) (hp : ∀ t, pw t ≤ recordCost ex (bits t)) :
    (∑ c : {c : N.Edge // keep c ∧ (N.src c = v ∨ N.dst c = v)}, cw c.val) +
      (∑ t : {t : P // N.attach t = v}, pw t.val) ≤
      localRecords N ex prior payload (fun u => u = v) := by
  have heq := OAI.Computability.BorderVNP.Packing.CellAddresses.filter_sum (fun c : N.Edge => keep c ∧ (N.src c = v ∨ N.dst c = v)) cw
  have hpq := OAI.Computability.BorderVNP.Packing.CellAddresses.filter_sum (fun t : P => N.attach t = v) pw
  have same {I : Type} (a b : Fintype I) (f : I → ℕ) :
      (∑ i ∈ @univ I a, f i) = ∑ i ∈ @univ I b, f i :=
    congrArg (fun t : Fintype I => ∑ i ∈ @univ I t, f i) (Subsingleton.elim a b)
  refine le_trans ((Nat.add_le_add ((same _ _ (fun c : {c : N.Edge // keep c ∧
      (N.src c = v ∨ N.dst c = v)} => cw c.val)).trans heq).le
      hpq.le)) ?_
  unfold localRecords testedWidth
  have he := sum_le_sum (s := (univ : Finset N.Edge)) (f := fun c =>
      if keep c ∧ (N.src c = v ∨ N.dst c = v) then cw c else 0)
    (g := fun c => (if N.src c = v then recordCost ex (N.width c) else 0) +
      (if N.dst c = v then recordCost ex (N.width c) else 0)) (fun c _ => by
      by_cases h : keep c <;> by_cases hs : N.src c = v <;> by_cases hd : N.dst c = v <;>
        simp [h,hs,hd] <;> have := hc c <;> omega)
  have hports := sum_le_sum (s := (univ : Finset P)) (f := fun t => if N.attach t = v then pw t else 0)
    (g := fun t => if N.attach t = v then recordCost ex (bits t) else 0) (fun t _ => by
      by_cases h : N.attach t = v <;> simp [h,hp t])
  rw [sum_add_distrib] at he
  have middle := Nat.add_le_add he hports
  refine le_trans ?_ ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _))
  convert! middle using 1
  congr! 3

/-- The sparse tie list fits in the public or expanded count of the owning site. -/
theorem tieRows_le (ex : Bool) (prior payload : N.Site → ℕ) (keep : N.Edge → Prop) (v : N.Site) :
    tieRows N keep v ≤ localRecords N ex prior payload (fun u => u = v) := by
  have h := local_incidence_le N ex prior payload v keep (fun _ => 1) (fun _ => 1)
    (fun c => Nat.le_add_right 1 _) (fun t => Nat.le_add_right 1 _)
  simpa [tieRows] using h

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFieldWeight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

/-- Field interpretation of a successful sequence of local box observations. -/
def fieldWeight {K : Type*} [Field K] (values : ℕ → K) (obs : List (Bool × Option ℕ)) : K :=
  (if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1) * ((obs.filterMap Prod.snd).map values).prod

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteCellDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldDirectory

open Crossing CellSparse
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- Original lanes incident to a site, in the domain of its local table. -/
abbrev Lane (s : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = s ∨ N.dst e = s}, Fin (N.width e.val)) ⊕
  (Σ p : {p : P // N.attach p = s}, Fin (bits p.val))

/-- One row of the literal site table, with all incidence and port bits decoded. -/
noncomputable def row {F : Type*} (table : N.Tables F) (s : N.Site) (k : ℕ) : F :=
  table s (fun e j => k.testBit (Fintype.equivFin (Lane N s) (.inl ⟨e,j⟩)).val)
    (fun p j => k.testBit (Fintype.equivFin (Lane N s) (.inr ⟨p,j⟩)).val)

variable {F : Type*} [Fintype F]

/-- Literal field-code positions, ordered by the private checker's row numbering. -/
noncomputable def rowIds (table : N.Tables F) (s : N.Site) : List ℕ :=
  List.ofFn fun i : Fin (2^Fintype.card (Lane N s)) => (Fintype.equivFin F (row N table s i.val)).val

end FieldDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalCubeHost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Cube Cube.Physical Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits} {F : Type*} [CommRing F]

/-- The packet layout of one selected geometry history. The bin capacity
bound makes the real directory into an injection into the padded slots. -/
structure FieldPacketPlan (N : Network D P bits) (F : Type*) [CommRing F] where
  /-- The actual cells containing the host tensor sites. -/
  Cell : Type
  finiteCell : Fintype Cell
  decEqCell : DecidableEq Cell
  /-- The cell containing each site. -/
  cell : N.Site → Cell
  /-- The cube has one more direction than this index. -/
  dimension : ℕ
  /-- Number of available symbols in each coordinate. -/
  alphabet : ℕ
  /-- Number of blocks per oriented bin. -/
  blocks : ℕ
  /-- Number of demand bits in each parallel copy. -/
  bitWidth : ℕ
  /-- Number of copies in a demand block. -/
  copies : ℕ
  /-- Number of base alternatives used by the cube selector. -/
  alternatives : ℕ
  /-- Supply wire parameter of the cube tables. -/
  supply : ℕ
  /-- Publicly enumerated crossing cables. -/
  count : ℕ
  /-- Public row order of the surviving crossing cables. -/
  order : N.CrossingEdge cell ≃ Fin count
  /-- Product label of each cell. -/
  label : Cell → Label (dimension+1) alphabet
  capacity : ∀ u, load (cablePair order (crossSrc N cell) (crossDst N cell) label)
    (crossWidth N cell ∘ order.symm) u ≤ blocks*(copies*bitWidth)
  /-- Each packet uses its actual scalar table. -/
  table : Packet dimension alphabet blocks → TableEntry dimension bitWidth copies alternatives supply → F
  valid : ∀ i, ValidTables (table i)

attribute [instance] FieldPacketPlan.finiteCell FieldPacketPlan.decEqCell

namespace FieldPacketPlan

variable (L : FieldPacketPlan N F)

end FieldPacketPlan
end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryWriter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- The seven-word writer fills just the declared interval. -/
theorem putWords_outside (m : Memory w) (a j : ℕ) (xs : List (Word w))
    (outside : j < a ∨ a + xs.length ≤ j) : putWords m a xs j = m j := by
  induction xs generalizing a m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at outside
    rw [putWords, ih (Function.update m a x) (a+1) (by omega), Function.update_of_ne (by omega : j ≠ a)]

/-- The output directory can be appended by emitting successive record intervals. -/
theorem putWords_append (m : Memory w) (a : ℕ) (xs ys : List (Word w)) :
    putWords m a (xs++ys) = putWords (putWords m a xs) (a+xs.length) ys := by
  induction xs generalizing m a with
  | nil => simp [putWords]
  | cons x xs ih => simp only [List.cons_append, List.length_cons, putWords, ih]; congr 1; omega

/-- The word at any written address is the matching source-list element. -/
theorem putWords_read (m : Memory w) (a : ℕ) (xs : List (Word w)) (i : Fin xs.length) :
    putWords m a xs (a+i) = xs[i] := by
  induction xs generalizing m a with
  | nil => exact i.elim0
  | cons x xs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putWords]
      rw [putWords_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putWords]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m a x) (a+1) k

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryEval
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- Immutable loop registers loaded from the common public frame. -/
structure Prepared (d : Layout) (privateBase liveBase : ℕ) (s : Reg → ℕ) : Prop where
  /-- The zero, one and two registers. -/
  constants : s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2
  /-- Scalar fields in registers 3–10. -/
  sizes : s 3 = d.teams ∧ s 4 = d.processors ∧ s 5 = d.literal ∧ s 6 = d.link ∧
    s 7 = d.sites ∧ s 8 = d.block ∧ s 9 = d.description ∧ s 10 = d.fields
  /-- Public array bases. -/
  bases : s 11 = privateBase ∧ s 12 = liveBase
  /-- Cached candidate counts and input strides. -/
  derived : s 13 = 2*d.entries ∧ s 14 = d.literal/d.block+2 ∧ s 15 = d.literal/2 ∧
    s 16 = d.stride ∧ s 17 = d.literal+(d.teams-1)*d.link ∧ s 18 = d.candidates

/-- Decode the public scalar parameters installed by the layout stage. -/
def frameLayout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let f := frameField pub mem
  ⟨f 1, f 2, f 3, f 4, f 67, f 68, f 69, f 66, f 70 + 1⟩

/-- Read the pair of words at the indexed placement entry. -/
def placement (mem : ℕ → ℕ) (base j : ℕ) : ℕ × ℕ :=
  (mem (base + j*2), mem (base + j*2 + 1))

/-- The seven native result registers in their wire order. -/
def result (s : Reg → ℕ) : Row := ⟨s 32,s 33,s 34,s 35,s 36,s 37,s 38⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val word_add)

variable {w : ℕ}

/-- The memory words emitted by a positive candidate; empty candidates emit none. -/
def output (w : ℕ) (r : Row) : List (Word w) :=
  if r.width = 0 then [] else r.words.map (word w)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA

/-- For one candidate it suffices to fit its half-open field and block endpoints.
The explicit index bound also covers a zero-width block during setup. -/
structure EndpointsFit (w start len block step : ℕ) : Prop where
  /-- Positive width is the Euclidean divisor. -/
  positive : 0 < block
  /-- Absolute block number. -/
  index : start/block+step < 2^w
  /-- End of the source field. -/
  fieldEnd : start+len < 2^w
  /-- End of the addressed uniform block. -/
  blockEnd : (start/block+step)*block+block < 2^w

/-- The private case uses the end of the actual two-word descriptor and both output
offsets. These numerical inequalities only refer to the original public layout. -/
def LayoutFitsPrivate (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i/2
  let start := j*d.description
  let block := d.literal/2
  let step := i%2
  let beginAt := max start ((start/block+step)*block)
  EndpointsFit w start d.description block step ∧
    base+j*2+1 < 2^w ∧ d.literal + beginAt < 2^w ∧ (dest j).2+beginAt < 2^w

/-- The live case uses its team/site entry in the two-word public placement array.
The stored offset and both intersection endpoints are checked before writing a row. -/
def LayoutFitsLive (d : Layout) (w base : ℕ) (dest : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  let j := i - 2*d.entries
  let k := d.literal/d.block+2
  let u := j/k
  let a := u/d.fields
  let team := a/d.processors
  let start := a%d.processors*d.stride + u%d.fields*(d.literal+(d.teams-1)*d.link)
  let site := start/d.block+j%k
  let entry := team*d.sites+site
  let beginAt := max start (site*d.block)
  EndpointsFit w start d.literal d.block (j%k) ∧
    base+entry*2+1 < 2^w ∧ (dest entry).2+(beginAt-site*d.block) < 2^w

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubePairDirectoryModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- Symbol at coordinate `i` of the packed product label. -/
def digit (d x i : ℕ) := x / d^i % d

/-- Rank of the increasing pair of symbols at one coordinate. -/
def pairDigit (d u v i : ℕ) := min (digit d u i) (digit d v i)*d + max (digit d u i) (digit d v i)

/-- One bit recording whether the source symbol is the larger symbol. -/
def flip (d u v i : ℕ) := (decide (digit d v i < digit d u i)).toNat

/-- Rank of the prefix of the sorted symbol pairs. -/
def cubeRank (d u v k : ℕ) := ∑ i ∈ range k, pairDigit d u v i * (d*d)^i

/-- Binary ordinal of the vertex on coordinates beyond the first. -/
def vertexNo (d u v k : ℕ) := ∑ i ∈ range k, if i=0 then 0 else flip d u v i*2^(i-1)

/-- Orientation of the nonempty prefix. -/
def orientation (d u v k : ℕ) := if k=0 then 0 else flip d u v 0

/-- The prefix is a packet precisely if its two labels differ at every scanned symbol. -/
def kind (d u v : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if digit d u i = digit d v i then 0 else kind d u v i

/-- Bank ordinal of block zero of this oriented packet. -/
def firstPacketIndex (d u v k blocks : ℕ) := (cubeRank d u v k*2 + orientation d u v k)*blocks

/-- Directory field at an absolute linear index. -/
def Layout.entry (l : Layout) (q f : ℕ) : ℕ :=
  let u := q/l.Z
  let v := q%l.Z
  match f with
  | 0 => kind l.d u v l.axes
  | 1 => firstPacketIndex l.d u v l.axes l.blocks
  | _ => vertexNo l.d u v l.axes

/-- Prefix image of the actual directory in shared word memory. -/
structure Image (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (mem : ℕ → ℕ) : Prop where
  fields : ∀ i < q, ∀ f < 3, mem (l.table+3*i+f) = l.entry i f
  outside : ∀ a, (a < l.table ∨ l.table+3*q ≤ a) → mem a = orig a

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Well-formed public endpoint descriptors with addressable total widths. -/
structure TableLayout.RowsFit (l : TableLayout) (w : ℕ) (row : ℕ → TableRow) : Prop where
  /-- All records have a valid kind and two in-range endpoints. -/
  labels : ∀ i < l.count, (row i).kind < 2 ∧ (row i).first < l.teams ∧ (row i).second < l.teams
  /-- Sum of every recorded width fits in one word. -/
  widths : (∑ i ∈ range l.count, (row i).width) < 2^w

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementPass
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

/-- Geometry and public dimensions read at the start of the placement pass. -/
structure Layout where
  /-- Start of the public frame. -/
  frame : ℕ
  /-- The two-word placement table for original sites. -/
  raw : ℕ
  /-- Number of original sites. -/
  entries : ℕ
  /-- Padded description width. -/
  desc : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Number of physical cables. -/
  cables : ℕ
  /-- Base of the two incidence words per cable. -/
  incidence : ℕ
  /-- Reserved address capacity for the checked report tail following supplied words. -/
  gap : ℕ

/-- Supplied counts follow the two incidence entries of each physical cable. -/
def Layout.supplied (l : Layout) := l.incidence+2*l.cables

/-- Zero-initialized running counts immediately follow the supplied counts. -/
def Layout.scratch (l : Layout) := l.supplied+l.cells

/-- Original cell destination in the first word of a placement record. -/
def Layout.owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) := before (l.raw+2*i)

/-- Total private description width in earlier records assigned to cell `c`. -/
def prefixCounts (owner : ℕ → ℕ) (desc i c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if owner j = c then desc else 0

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteEndpoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment

variable {w p r k a d m g : ℕ} {Q Γ : Type}

/-- The sign of an accepted endpoint execution. Rejection and absorbed zero halt with value zero. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .done (some true) => true
  | _ => false

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- The seven words and their ordinal in the working bank. -/
def rangeBank (s : Bank w) : Range w := ⟨s 8,s 9,s 10,s 11,s 12,s 13,s 14,s 15⟩

/-- The start-of-directory frame in actual initialized shared memory. -/
def directoryFrame (pub : Arg → Word w) (m : Memory w) (i : Word w) := m (pub 0 + i).val

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceStripe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Source word for the `i`-th bit of the serialized geometry advice. -/
def Stripe.src (a : Stripe) (stride i : ℕ) := i/a.width*stride+a.offset+i%a.width

/-- Memory after the first `n` geometry-advice bits have been copied. -/
def Stripe.image (a : Stripe) (stride : ℕ) {α : Type*} (m : ℕ → α) (n j : ℕ) : α :=
  if a.dense ≤ j ∧ j-a.dense < n then m (a.src stride (j-a.dense)) else m j

structure State (a : Stripe) (stride w : ℕ) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  one : z.reg 1 = 1
  offset : z.reg 6 = a.offset
  width : z.reg 7 = a.width
  dest : z.reg 8 = a.dense
  strideEq : z.reg 11 = stride
  count : z.reg 12 = a.words*w
  cursor : z.reg 13 = i
  mem : z.mem = a.image stride m i

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding DiagonalResidueRAM

variable {σ : Type*} {o b w u v : ℕ}

/-- The valid flag read by the native output guard. -/
def validBit (t : Table σ o b) (x : σ → Bool) : Bool := readBit t x t.valid

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeSharedRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Layout supplied by the public declaration, group-assignment and data passes. -/
structure Layout where
  /-- Common frame address. -/
  frame : ℕ
  /-- Alphabet size at the chosen coordinate. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- The chosen coordinate. -/
  axis : ℕ
  /-- Header of the declaration block. -/
  header : ℕ
  /-- Address of the declared crossing widths. -/
  lengths : ℕ
  /-- Fixed selector width of each distinct group pair. -/
  selectors : ℕ
  /-- Address of the symbol-to-team array. -/
  owners : ℕ
  /-- Base of the ordered endpoint buffers. -/
  banks : ℕ
  /-- Fixed spacing between successive endpoint buffers. -/
  stride : ℕ
  /-- The seven-word transmission array. -/
  records : ℕ
  /-- Count of data records at the beginning of the array. -/
  dataCount : ℕ

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Memory after skipping or processing this range. -/
def finishedMemory (role : Option Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (bits : ℕ → Bool) : Memory w :=
  role.elim m fun mode => rangeMemory mode pub s m bits (s 11).val

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISARelayProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- At this physical quotient, both addressed copies of the transmission are
Boolean and agree. -/
def RelayWordAgrees (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop :=
  let x := mem (routedAddress pub mem u v y q)
  x = mem (routedAddress pub mem y v u q) ∧ x < 2

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSequence
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

namespace Evaluator

variable (a b : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

def join :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) →
    Returns (.seq a b) pub macros s m
  | ⟨x,y⟩ => ⟨⟨x.val.1 ++ y.val.1,y.val.2⟩,x.property.seq y.property⟩

/-- Joining successive runs is a bijection. The second run starts in exactly the
register bank and shared memory returned by the first. -/
noncomputable def seqReturnEquiv :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) ≃
    Returns (.seq a b) pub macros s m := by
  apply Equiv.ofBijective (join a b pub macros s m)
  constructor
  · rintro ⟨⟨⟨es,t,mt⟩,ra⟩,⟨⟨fs,z,mz⟩,rb⟩⟩ ⟨⟨⟨es',t',mt'⟩,ra'⟩,⟨⟨fs',z',mz'⟩,rb'⟩⟩ h
    have he := congrArg Subtype.val h
    change (⟨es ++ fs,z,mz⟩ : List (TeamRAM.Event w) × Bank w × Memory w) = ⟨es' ++ fs',z',mz'⟩ at he
    obtain ⟨history,final⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl,rfl⟩ := ra.eq_of_shared_events ra' history
    obtain rfl := List.append_cancel_left history
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj final
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,fs,gs,he,ra,rb⟩ := Runs.seq_iff.mp run
    exact ⟨⟨⟨⟨fs,t,mt⟩,ra⟩,⟨⟨gs,z,mz⟩,rb⟩⟩,Subtype.ext (Prod.ext he.symm rfl)⟩

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPaddingSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Sum of the common header and the two round-robin leg lengths in this physical block. -/
def BroadcastFrame.usedPrefix (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (width : Fin f.teams → Fin f.teams → ℕ) (v : Fin f.teams) : ℕ :=
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  f.header + Routing.legLoad fit.three width u v + Routing.legLoad fit.three width v u

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.LabelIndexImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Destination cell and interval width in the original seven-word delivery. -/
def deliveryAt (l : Layout) (m : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  let b := l.deliveries+i*7
  (m (b+4),m (b+6))

/-- Live cable volume, excluding same-cell rows already absorbed. -/
def liveWidth (r : Cable) := if r.src = r.dst then 0 else r.width

/-- Valid cell ordinals in the actual descriptors. -/
structure Endpoints (l : Layout) (m : ℕ → ℕ) : Prop where
  /-- Both endpoints of every cable row belong to the layout. -/
  cables : ∀ i < l.cableCount, (cableAt l m i).src < l.cells ∧ (cableAt l m i).dst < l.cells
  /-- Each delivery addresses one of the cells. -/
  deliveries : ∀ i < l.deliveryCount, (deliveryAt l m i).1 < l.cells

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

/-- A common bound for public parameters, array indices and the stored cell offsets.
Only the second word of a descriptor is subsequently used in address arithmetic. -/
structure Sizes (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (B : ℕ) : Prop where
  /-- All enumerated candidate indices. -/
  candidates : d.candidates ≤ B
  /-- Processor literal width. -/
  literal : d.literal ≤ B
  /-- Padded private-description width. -/
  description : d.description ≤ B
  /-- Width of an initial site block. -/
  block : d.block ≤ B
  /-- Number of sites. -/
  sites : d.sites ≤ B
  /-- Consecutive slot distance between processors. -/
  stride : d.stride ≤ B
  /-- Offset of the extra field after literal and exterior inputs. -/
  extraStart : d.literal+(d.teams-1)*d.link ≤ B
  /-- The two placement-table base addresses. -/
  bases : pb ≤ B ∧ lb ≤ B
  /-- The offsets actually fetched in the private and live placement arrays, including
  the unused terminal candidates. -/
  offsets : (∀ j ≤ B, (pp j).2 ≤ B) ∧ (∀ j ≤ B^2+(2*B^2+B), (lp j).2 ≤ B)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACellBanks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

/-- Layout of cell labels, team assignments and destination bank directory. -/
structure Layout where
  /-- Primary scratch frame. -/
  frame : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Coordinate alphabet size. -/
  groups : ℕ
  /-- Base of the cell label codes. -/
  labels : ℕ
  /-- Base of the greedy owner word for each group. -/
  owners : ℕ
  /-- Output table of pairs of words. -/
  dest : ℕ
  /-- Base of the receiving bank arena. -/
  bankStart : ℕ
  /-- Fixed address stride between two consecutive cell banks. -/
  stride : ℕ
  /-- Base of the powers of the coordinate alphabet. -/
  powers : ℕ
  /-- Cube control block holding the chosen coordinate. -/
  header : ℕ
  /-- Shared address controls for the cell bank and task directories. -/
  controls : ℕ
  /-- Publicly declared coordinate index. -/
  axis : ℕ
  /-- The positional factor used to decode this coordinate. -/
  place : ℕ

/-- The group owning one cell, read as a base-alphabet digit of its actual label. -/
def Layout.group (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := (mem (l.labels+c)/l.place)%l.groups

/-- The owner's team word for one cell. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := mem (l.owners+l.group mem c)

/-- Address of this cell's first supplied input word. -/
def Layout.bank (l : Layout) (c : ℕ) : ℕ := l.bankStart+c*l.stride

/-- Exact output memory on the completed prefix, including all outside words. -/
def Layout.written (l : Layout) (orig : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => orig
  | i+1 => Function.update (Function.update (l.written orig i) (l.dest+2*i) (l.owner orig i))
      (l.dest+2*i+1) (l.bank i)

/-- Reads outside the output prefix still see the original word. -/
theorem Layout.written_outside (l : Layout) (orig : ℕ → ℕ) (i a : ℕ)
    (off : a < l.dest ∨ l.dest+2*i ≤ a) : l.written orig i a = orig a := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [written, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega)

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChoiceDecoder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Number of actual private choices made by rows strictly before row `k`. -/
def choiceOffset (rows : ℕ → Range w) (self : Word w) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if (rows i).selected self = some (some .sharedHere) then (rows i).width.val else 0

/-- Read row `i`, slot `j` from the chronological stream at its absolute bit offset.
Out-of-range accesses have a fixed default and never contribute to the encoded stream
when its length matches the directory. -/
def decodeChoices (rows : ℕ → Range w) (self : Word w) (bs : List Bool) (i j : ℕ) : Bool :=
  (bs[choiceOffset rows self i + j]?).getD false

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The gather loop's persistent registers also retain the operands for packing. -/
def Layout.gatherFrame (l : Layout) (valid : Bool) : Frame :=
  ⟨l.temp,l.count,l.width,l.dest,valid.toNat,l.count*l.width⟩

variable {w : ℕ}

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyBits (WordsAt BitsAt outputMemory)

variable {w : ℕ}

/-- The concrete memory image of the bit gather followed by the word stores. -/
def resultMemory (m : Memory w) (l : Layout) (xs : List (List Bool)) : Memory w :=
  outputMemory (putBits m l.temp xs.flatten) l.dest xs

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySort
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open PackedHistogram.Stable (first source code source_word code_rank source_size)

/-- One sorted payload array followed by the original-order array of position words. -/
abbrev Bank (b : ℕ) := Fin (2^b) ⊕ Fin (2^b)

noncomputable def position (w : ℕ) (i : ℕ) : Fin w → Bool :=
  (numberWords w).symm (Fin.ofNat (2^w) i)

def stampBits {b k w : ℕ} (i : Fin (2^b)) (pos : Fin w → Bool) :
    Fin (w+b) → Expr (Expanded b k w) :=
  prepend (fun j => .input (i,ordinalPin k w j)) (fun j => .const (pos j))

noncomputable def stamped (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (Frame.initial id).step fun ij => stampBits ij.1 (position w ij.1.val) ij.2

noncomputable def inverse (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  (phases b le_rfl (stamped b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- All payloads in ascending cell/ordinal order and all returned addresses share
a single execution of the first sort. -/
noncomputable def sortedFrame (b k w : ℕ) : Frame (Stable.Input b k w) (Bank b × Fin w) :=
  (((inverse b k w).withInput.select (fun p : Bank b × Fin w =>
    p.1.elim (fun i => .inl (i,weightPin k b p.2)) (fun i => .inr (i,p.2)))).subst (first b k w))

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepareGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Memory obtained by setting the two constant cells and gathering the public input. -/
def queryMemory (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Memory w :=
  putBits (setConstants m base) (base+2) (List.ofFn x)

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryOccupiedRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
open scoped Classical

def limited (p : ℕ → ℕ × ℕ) (count i : ℕ) := if i < count then p i else (0,0)

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressStarts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddresses CellAddressCircuit ParseBatchSort Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) (c : Fin C)

omit [Fintype P] in
theorem supplyBound (u : Supplied N cell c) : suppliedRow N cell c edgeID portID u < (m+m)+n := by
  unfold suppliedRow
  exact Fin.isLt _

variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit in
/-- The three returned region ends count actual live bits with no unused padding in the cell. -/
theorem frame_marker (j : Fin 3) :
    value (fun b => (frame F).eval x (marker j c,b)) =
      guessedSize N cell c + (if j = 0 then 0 else siteSize N cell c aux) +
        (if j = 2 then suppliedSize N cell c else 0) := by
  have hm : (data F x).address (fun v => (F.cells v).val) (marker (s := s) (m := m) (n := n) j c) = (F.cells c).val := by
    fin_cases j <;> rfl
  rw [prior N cell aux siteID edgeID portID F c _ h fit hm]
  fin_cases j
  · change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < m+c.val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < m+c.val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < m+c.val := by have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < m+c.val := by have := c.isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val := by have := c.isLt; omega
    simp [old,vs,us,guessedSize]
    congr 6; exact Subsingleton.elim _ _
  · let lim := (m+C)+(s+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by dsimp [lim]; have := c.isLt; omega
    simp [old,vs,us,guessedSize,siteSize]
    congr 6 <;> exact Subsingleton.elim _ _
  · let lim := ((m+C)+(s+C))+(((m+m)+n)+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by
      dsimp [lim]; have := supplyBound N cell edgeID portID c u; omega
    simp [old,vs,us,guessedSize,siteSize,suppliedSize]
    congr 6 <;> exact Subsingleton.elim _ _

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableTriples
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

def live (e : Fin m) : Expr (Work σ m n k) :=
  ((OAI.Computability.BorderVNP.ParseRecords.eqWord (label e true) (label e false)).not).and ((OAI.Computability.BorderVNP.ParseRecords.eqWord (width F e) (fun _ => .const false)).not)

def masked (hk : k ≤ b) (hw : w ≤ b) (p : (Fin m × Fin 3) × Fin b) : Expr (Work σ m n k) :=
  (live F p.1.1).and (column F hk hw p.1.1 p.1.2 p.2)

/-- The exported rows form a contiguous, row-major array of triples. -/
noncomputable def frame (hk : k ≤ b) (hw : w ≤ b) : Frame σ (Fin (m*3) × Fin b) :=
  ((labels F).withInput.step (masked F hk hw)).select fun ij => (finProdFinEquiv.symm ij.1,ij.2)

/-- Word offset in the flat cable array. -/
def index (i : Fin m) (c : Fin 3) : Fin (m*3) := finProdFinEquiv (i,c)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyRAMBroadcast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM VPVNP.TapeWord

variable {w b R d : ℕ}

/-- Native input word at a row and coordinate. -/
def fieldWord (w : ℕ) (xs : List (List Bool)) (i : Fin R) (j : Fin d) : Word w :=
  word w (value (xs[(finProdFinEquiv (i,j)).val]?.getD []))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionHeaderFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

variable {R d b w : ℕ}

/-- The native reader interprets a flat claim bank in consecutive fields of the public width. -/
def splitFields (width count : ℕ) (bits : List Bool) : List (List Bool) :=
  (List.replicate count width).splitLengths bits

end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxOrdinal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

/-- The first merged ordinal reserved for a site. -/
def base (owner count : Fin s → ℕ) (v : Fin s) : ℕ :=
  ∑ i, if owner i = owner v ∧ i < v then count i else 0

/-- The stable table is the concatenation of the sites owned by this cell. -/
theorem table_eq_filtered (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    table owner boxes cell = ((List.finRange s).filter fun i => owner i = cell).flatMap boxes := by
  unfold table entries
  rw [List.ofFn_eq_map]
  generalize List.finRange s = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : owner i = cell <;> simp [he,ih]

/-- The directory's public count includes all local list entries, even unused ones. -/
theorem table_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    (table owner boxes cell).length = ∑ i, if owner i = cell then (boxes i).length else 0 := by
  simp only [table,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

/-- Input bit rows carry the owning cell and the number of one-copy box entries. -/
abbrev Input (s k w : ℕ) := Fin s × (Fin k ⊕ Fin w)

def slot (s : ℕ) : Fin s ↪ Fin (2^Nat.clog 2 s) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

def pad (u : Stable.Input (Nat.clog 2 s) k w) : Input s k w ⊕ Unit :=
  if h : u.1.val < s then .inl (⟨u.1.val,h⟩,u.2) else .inr ()

noncomputable def source (s k w : ℕ) : Frame (Input s k w) (Stable.Input (Nat.clog 2 s) k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select pad

/-- Public Boolean circuit returning a base box number at each real site row. -/
noncomputable def frame (s k w : ℕ) : Frame (Input s k w) (Fin s × Fin w) :=
  ((Stable.frame (Nat.clog 2 s) k w).subst (source s k w)).select fun ij => (slot s ij.1,ij.2)

/-- Decoded owner word of one real input row. -/
def ownerWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inl j)

/-- Decoded one-copy box count, independent of the multiplicity of the local tensor. -/
def countWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inr j)

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort

/-- Words between two source ordinals in their common cell. Other cells and padding
can appear anywhere in the raw rectangle. -/
def inside {n : ℕ} (key : Fin n → ℕ) (lo hi : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (key i = key lo ∧ lo < i ∧ i < hi)

/-- Natural address of the indicated word after the left marker in the sorted table. -/
def innerIndex {n : ℕ} (lo hi : Fin n) (i : Fin (hi.val-lo.val-1)) : Fin n :=
  ⟨lo.val+1+i.val,by have := hi.isLt; have := i.isLt; omega⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryMarkers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Markers

open PackedHistogram ParseBatchSort

/-- Marker keys are fixed, data keys come from the current public site locations,
and padding belongs to the spare bucket just above the real cells. -/
def key {C N : ℕ} (owner : Fin N → Fin C) : Row C N → ℕ
  | .start c | .stop c => c.val
  | .data j => (owner j).val
  | .pad => C

/-- Only data rows contribute public payload. The marker values themselves are
skipped by the native section-address calculation. -/
def word {C N : ℕ} (data : Fin N → ℕ) : Row C N → ℕ
  | .data j => data j
  | _ => 0

variable {C N b : ℕ} (fit : C+N+C ≤ 2^b)

end CellPacketGeometry.Markers

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputStaged
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- Exact cost including unpacking, shared gate evaluation, and output scatter. -/
def stagedTicks (w u k o b : ℕ) : ℕ :=
  GeometryAdvicePrepare.stageTicks u k (packetCount u k o b) w + ticks o b

/-- The packed gate and output advice and the input query exist at real memory addresses. -/
structure Input (pub : Arg → Word w) (m : Memory w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The first packer reads its four true frame words. -/
  packFrame : GeometryAdvicePrepare.frame98 pub m dense start (packetCount u t.size o b)
  /-- The output processor reads its five true frame words. -/
  outputFrame : l.loaded pub m
  /-- The delivered literal packet holds the gate records and the appended output directory. -/
  bits : DiagonalTallyBits.WordsAt m dense
    ((payload w base start t.circuit src ++ referenceWords w base t).map BurstRAM.wordBits)
  /-- The indirect input list points to the actual query bits. -/
  sources : ∀ i, m (src i) = wordBit w (x i)

/-- The complete output array and all memory outside the four writable intervals. -/
structure Result (m mz : Memory w) (l : Layout) (base start : ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- Packed word values agree with the original high-to-low geometry bit numbering. -/
  words : ∀ i : Fin o, mz (l.dest+i.val) =
    word w (ParseBatchSort.value fun j => (t.bit i j).read id (Sum.elim x Fin.elim0)
      (t.program.run (Sum.elim x Fin.elim0)))
  /-- Valuations, packet words, gather bits and packed outputs are the sole mutable regions. -/
  outside : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
    (a < start ∨ start+packetCount u t.size o b ≤ a) →
    (a < l.temp ∨ l.temp+o*b ≤ a) → (a < l.dest ∨ l.dest+o ≤ a) → mz a = m a

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyCellReports
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- The gadget words precede the variable-length use tail. Addresses here are indices
in the private macro's full assignment, including its private wires. -/
def countFields (base gadgets width : ℕ) : List (List ℕ) :=
  List.ofFn fun g : Fin gadgets => List.ofFn fun j : Fin width => base+g.val*width+j.val

@[simp] theorem countFields_length (base gadgets width : ℕ) :
    (countFields base gadgets width).length = gadgets := by simp [countFields]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCellAddressScatter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing
open scoped Classical

variable {D m n : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

end Packing.CellAddresses

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

/-- Compiled external input address after stripping the private prefix of its cell. -/
noncomputable def suppliedSlot (x : σ → Bool) (c : Fin C) (view : View s m n C) (lane : ℕ) : ℕ :=
  value (fun j => (frame F).eval x (view,j)) + lane -
    value (fun j => (frame F).eval x (.inr (.inr (1,c)),j))

include h fit

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataLastWrite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory Function

variable {w : ℕ}

/-- The four transfer columns that concern a data destination. These are read from
the scheduler image by `DataWriter.range_fields`; the source columns locate
the source team and its prepared data. -/
structure DataColumns (rows : ℕ → Range w) (d : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → ℕ) (origin stride : ℕ) : Prop where
  /-- All entries of the data prefix have tag one. -/
  kind : ∀ i : Fin (d.directory pp lp).length, (rows i).kind = 1
  /-- Destination team is the owner of the actual cell. -/
  team : ∀ i : Fin (d.directory pp lp).length, (rows i).teamB.val = owner (d.directory pp lp)[i.val].cell
  /-- Length of the exact populated delivery piece. -/
  width : ∀ i : Fin (d.directory pp lp).length, (rows i).width.val = (d.directory pp lp)[i.val].width
  /-- Receiver location is its physical bank base plus the within-cell slot. -/
  destination : ∀ i : Fin (d.directory pp lp).length,
    (rows i).dstB.val = origin+(d.directory pp lp)[i.val].cell*stride+(d.directory pp lp)[i.val].slot

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBroadcast
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Packing VPVNP.VerifierNetwork

/-- Child-major recursive numbering of physical profile slots. The ordering of
each node's own fixed pins is supplied by its actual site descriptor. -/
def broadcastOrder {G : ℕ → Type} (k : ℕ) (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) :
    (n : ℕ) → Slot k G n ≃ Fin (broadcastWidth k width n)
  | 0 => ⟨Empty.elim,Fin.elim0,(fun j => nomatch j),(fun j => Fin.elim0 j)⟩
  | n+1 =>
    let children := ((Equiv.refl (Fin k)).prodCongr (broadcastOrder k width order n)).trans finProdFinEquiv
    (children.sumCongr (order n)).trans finSumFinEquiv

variable {α : Type*} {active reserve : ℕ}

/-- Place the actual bit at its directory position and force every unused slot to zero. -/
def paddedProfile (order : α ≃ Fin active) (bits : α → Bool) (i : Fin reserve) : Bool :=
  if h : i.val < active then bits (order.symm ⟨i.val,h⟩) else false

/-- Recover active bits from their assigned physical positions. -/
def readProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (word : Fin reserve → Bool) : α → Bool :=
  fun i => word ((order i).castLE fit)

/-- Accept exactly the flag-tested active profile with a canonically zero padding tail. -/
def validProfile (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop)
    (word : Fin reserve → Bool) : Prop :=
  ok (readProfile order fit word) ∧ ∀ i, active ≤ i.val → word i = false

/-- Padded physical bank words satisfying the flag and padding test have exactly
the same valid choices as the original active slot bank. -/
def acceptedPadded (order : α ≃ Fin active) (fit : active ≤ reserve) (ok : (α → Bool) → Prop) :
    {bits : α → Bool // ok bits} ≃ {word : Fin reserve → Bool // validProfile order fit ok word} := by
  have rd (bits : α → Bool) : readProfile order fit (paddedProfile order bits) = bits := by
    funext i
    simp only [readProfile,paddedProfile,Fin.val_castLE,dite_eq_left (order i).isLt,Fin.eta,Equiv.symm_apply_apply]
  refine ⟨fun b => ⟨paddedProfile order b.val,(rd b.val).symm ▸ b.property,fun i hi => dite_eq_right (not_lt.mpr hi)⟩,
    fun w => ⟨readProfile order fit w.val,w.property.1⟩,fun b => Subtype.ext (rd b.val),fun w => ?_⟩
  apply Subtype.ext
  funext i
  by_cases h : i.val < active
  · simp [paddedProfile,readProfile,h]
  · exact (dite_eq_right h).trans (w.property.2 i (Nat.le_of_not_gt h)).symm

/-- Convert any checked history equivalence, including one obtained by restricting
the physical states to their width capacities, to the same reserved broadcast bank. -/
def acceptedBroadcastOfEquiv {I : Type*} (order : α ≃ Fin active) (fit : active ≤ reserve)
    (ok : (α → Bool) → Prop) (checked : I ≃ {bits : α → Bool // ok bits}) :
    I ≃ {word : Fin reserve → Bool // validProfile order fit ok word} :=
  checked.trans (acceptedPadded order fit ok)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCablePhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex Function

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The embedding keeps each surviving cable in the original physical edge order. -/
def wireOrd : N.CrossingEdge cell ↪ Fin m := (Embedding.subtype _).trans edgeID

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryAllWordProjection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing VPVNP.VerifierNetwork

variable {k b : ℕ} {W V G : ℕ → Type}
    [∀ j, Fintype (W j)] [∀ j, Fintype (V j)] [∀ j, Fintype (G j)]

/-- Every local state projection commutes with the retained word and the validity
wire on arbitrary child states and arbitrary local profile guesses. -/
def StepsProject (pick : ∀ j, V j → W j) (aug : Steps k b W G) (plain : Steps k b V G) : Prop :=
  ∀ j hj (x : LocalPins k (W j) (G j) → Bool) (r : Result (V (j+1))),
    (aug j hj).eval x (Sum.map (pick (j+1)) id r) =
      (plain j hj).eval (x ∘ Sum.map (Prod.map id (pick j)) id) r

/-- Correspondence of two arrays of leaf frames in the original row-major tree. -/
def LeavesProject {U Z : Type*} (rel : U → Z → Prop) : (n : ℕ) → Leaves k U n → Leaves k Z n → Prop
  | 0, u, z => rel u z
  | n+1, u, z => ∀ i, LeavesProject rel n (u i) (z i)

variable {σ τ : Type*} [Fintype σ] [Fintype τ]
    {pick : ∀ j, V j → W j} {aug : Steps k b W G} {plain : Steps k b V G}

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamContraction

variable {R r w link : ℕ}

/-- Literal bits occupy the initial contiguous segment of a processor. -/
theorem publicPortEquiv_literal (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inl a)) = (u,j,⟨a.val,by have := a.isLt; omega⟩) := rfl

/-- The additional pin field starts immediately after the partner fields. -/
theorem publicPortEquiv_pin (u : Fin (R+1)) (j : Fin r) (a : Fin w) :
    publicPortEquiv R r w link (.inl (u,j,.inr a)) =
      (u,j,⟨w+R*link+a.val,by have := a.isLt; omega⟩) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · rfl
  · rfl
  change w + (R*link+a.val) = w+R*link+a.val
  omega

variable {t d inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFreeGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Packing.Directory Function

variable {R r w link V g : ℕ}

/-- Split a team's original processor ordinals at the grid site block boundaries. -/
def publicLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    PublicPort R r w link ↪ Σ _ : FreeBlock R V, Fin g where
  toFun p :=
    let a := (teamOrdinal p).val
    ⟨(p.1,⟨a/g,(Nat.div_lt_iff_lt_mul hg).mpr ((teamOrdinal p).isLt.trans_le room)⟩),
      ⟨a%g,Nat.mod_lt _ hg⟩⟩
  inj' := by
    intro p q h
    have ht := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.1) h
    have hs := congrArg (fun a : Σ _ : FreeBlock R V, Fin g => a.1.2.val*g+a.2.val) h
    change (teamOrdinal p).val/g*g+(teamOrdinal p).val%g =
      (teamOrdinal q).val/g*g+(teamOrdinal q).val%g at hs
    simp only [Nat.div_add_mod'] at hs
    exact Prod.ext ht (finProdFinEquiv.injective (Fin.ext hs))

/-- The literal and pin slots alone are injected into the same padded site words. -/
def freeLane (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g) :
    FreePort R r w ↪ Σ _ : FreeBlock R V, Fin g :=
  (Embedding.inl.trans (publicPortEquiv R r w link).toEmbedding).trans (publicLane hg room)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPathSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM RoutingISA

variable {w u v k : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (s : Bank w) (mem : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
variable (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
variable (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
variable (hframe : packFrame pub mem dense start (6+3*k+u))
variable (hbits : DiagonalTallyBits.WordsAt mem dense ((payload w base start c src).map BurstRAM.wordBits))
variable (hsrc : ∀ i, mem (src i) = wordBit w (x i))

/-- Signed contribution of a chronological trace. -/
def signedWeight (es : List (TeamRAM.Event w)) : ℤ :=
  (es.map fun e => e.sign.value).prod

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLeadSum
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
variable {w : ℕ} {S : Type*}

def unsigned : TeamRAM.Instr w S → Bool
  | .call .. => false
  | .localStep _ z => z == .plus
  | _ => true

variable {u v k : ℕ}

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding
variable {w u o b : ℕ}

/-- The output reader's directory derived from the preceding five contiguous regions. -/
def output (fresh u k o b w : ℕ) : GeometryOutput.Layout :=
  ⟨packed fresh u k o b w+(6+3*k+u),temp fresh u k,dest fresh u k o b,o,b⟩

/-- Choose the geometry operands inside the 81-word extended frame. Every other
operand retains its value for the tally, cube, public directory and entry routines. -/
def fields (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81) : Word w :=
  let l := output fresh u k o b w
  match j.val+31 with
  | 96 => word w off
  | 97 => word w ell
  | 98 => word w (dense fresh u k o b)
  | 99 => word w (packed fresh u k o b w)
  | 100 => word w (GeometryOutput.packetCount u k o b)
  | 101 => word w w
  | 104 => word w l.refs
  | 105 => word w l.temp
  | 106 => word w l.dest
  | 107 => word w l.count
  | 108 => word w l.width
  | _ => old j

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VerifierNetwork GeometryFrameEncoding

variable {σ : Type*} [Fintype σ] {a b o : ℕ}

/-- One physical word array followed by an arbitrary further array and a validity flag. -/
noncomputable def prepend (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    Frame σ (Outputs (a+o) b) :=
  (Crossing.parallelFrame p f).select (Sum.elim
    (fun q => Fin.addCases (fun i => Sum.inl (i,q.2)) (fun i => Sum.inr (.inl (i,q.2))) q.1)
    (fun _ => Sum.inr (.inr ())))

@[simp] theorem prepend_first (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin a) (j : Fin b) :
    (prepend p f).eval x (.inl (i.castAdd o,j)) = p.eval x (i,j) := by simp [prepend]

@[simp] theorem prepend_rest (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) (i : Fin o) (j : Fin b) :
    (prepend p f).eval x (.inl (Fin.natAdd a i,j)) = f.eval x (.inl (i,j)) := by simp [prepend]

@[simp] theorem prepend_valid (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b))
    (x : σ → Bool) : (prepend p f).eval x (.inr ()) = f.eval x (.inr ()) := by simp [prepend]

@[simp] theorem prepend_size (p : Frame σ (Fin a × Fin b)) (f : Frame σ (Outputs o b)) :
    (prepend p f).size = p.size+f.size := by simp [prepend]

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA GeometryAdvice DiagonalResidueRAM
variable {u w : ℕ}

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket

open Word CellSparse ParseBatchSort VPVNP.VerifierNetwork

variable {I : Type*} (x : I → ℕ)

variable [Fintype I]

/-- A gate list emits every word of every typed site packet. The input frame,
which can compute addresses shared by many records, is charged only once. -/
theorem exists_tapeFrame {S σ : Type*} [Fintype S] [Fintype σ] (rows : S → List (RecordCode I)) (w : ℕ)
    (source : Frame σ (S × I × Fin w)) :
    let O := Σ s : S, Fin (tape (rows s)).length
    ∃ f : Frame σ (O × Fin w),
      f.size ≤ source.size + 1 + (∑ z : O, (tape (rows z.1))[z.2].nodes) * (100*(w+1)^2) ∧
      ∀ x (z : O),
        let fields := fun i => value (fun j => source.eval x (z.1,i,j))
        (tape (rows z.1))[z.2].Fits w fields →
        value (fun j => f.eval x (z,j)) = (Packet.fieldList Packet.record
          ((rows z.1).map (RecordCode.read fields)))[z.2.val]?.getD 0 := by
  classical
  intro O
  let leaf (z : O) := ((tape (rows z.1))[z.2].frame w).subst
    (Frame.initial (fun i : I × Fin w => (z.1,i)))
  obtain ⟨joint,hs,he⟩ := Crossing.exists_parallelFrames leaf
  let pins (i : O × Fin w) : Σ _ : O, Fin w := ⟨i.1,i.2⟩
  refine ⟨(joint.select pins).subst source, ?_, ?_⟩
  · have hl (z : O) : (leaf z).size ≤ (tape (rows z.1))[z.2].nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (tape (rows z.1))[z.2].frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hl t)
    rw [← Finset.sum_mul] at hsum
    simp only [Frame.subst_size,Frame.select_size]
    exact (Nat.add_le_add_left (hs.trans (Nat.add_le_add_left hsum 1)) _).trans_eq (by omega)
  · intro x z fields hfit
    let input := fun p : I × Fin w => source.eval x (z.1,p)
    have hv : (fun j => ((joint.select pins).subst source).eval x (z,j)) =
        ((tape (rows z.1))[z.2].frame w).eval input := by
      funext j
      simp [pins,he,leaf,input]
      congr 1
      funext k
      simp
    rw [hv,(tape (rows z.1))[z.2].frame_value w input hfit, ← tape_eval fields (rows z.1)]
    simp [fields,input]

end Packing.BankPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse Word ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ)

/-- Decode emitted fields to the public records. All remaining operands come from
the fixed one-copy site, including the local directory ID and the two strides. -/
def decode (get : Operand (∑ r, w r) → ℕ) : List Record :=
  (List.ofFn (fun k : Fin (∑ r, w r) =>
    let b := (finSigmaFinEquiv (n := w)).symm k
    Record.equal (get none) 1 ⟨get (some (some (k,false))),w b.1,1⟩
      ⟨get (some (some (k,true))),∑ r, w r,1⟩)) ++
    [.box 0 (get (some none)) (get none) (∑ r, w r)]

variable {K : Type*} [Field K] {D m : ℕ} (e : PaidIdentity K D m)

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- ABI entries for cable rows, private/live placements, and supplied wire offsets. -/
structure Header (head origin m C J : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Cable triples start at the geometry result. -/
  cables : mem (head+6) = origin
  /-- Sparse edge capacity includes hole slots. -/
  edges : mem (head+7) = m
  /-- Native cell ordinals range up to this count. -/
  cells : mem (head+11) = C
  /-- The private pairs are overwritten in place by the private prefix stage. -/
  privatePairs : mem (head+64) = (bases origin m C J).privatePairs
  /-- Live pairs already carry their final supplied offsets. -/
  livePairs : mem (head+65) = (bases origin m C J).livePairs
  /-- The cable source/destination supplied offsets follow the triples. -/
  ends : mem (head+87) = (bases origin m C J).ends

/-- Native boot copies public argument j+1 into frame slot j. -/
def core {W : ℕ} (other : Arg → Word W) (origin m C : ℕ) (i : Arg) : Word W :=
  match i.val with
  | 7 => word W origin
  | 8 => word W m
  | 12 => word W C
  | _ => other i

/-- The three array pointers carried in the 81-word extended header. -/
def extension {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81) : Word W :=
  let h := bases origin m C J
  match i.val+31 with
  | 64 => word W h.privatePairs
  | 65 => word W h.livePairs
  | 87 => word W h.ends
  | _ => other i

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketEncodeModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open RationalHitting.StackLanguage

/-- Chronological stores of Boolean-valued machine words in shared memory. -/
def putDigits (m : ℕ → ℕ) (dst : ℕ) : List Bool → ℕ → ℕ
  | [] => m
  | b :: bs => putDigits (Function.update m dst b.toNat) (dst+1) bs

/-- The encoder preserves every address outside its output interval. -/
theorem putDigits_outside (m : ℕ → ℕ) (dst j : ℕ) (bs : List Bool)
    (outside : j < dst ∨ dst+bs.length ≤ j) : putDigits m dst bs j = m j := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [putDigits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ dst)]

/-- The output interval reads back the original Boolean digits in order. -/
theorem putDigits_read (m : ℕ → ℕ) (dst : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putDigits m dst bs (dst+i) = bs[i].toNat := by
  induction bs generalizing m dst with
  | nil => exact i.elim0
  | cons b bs ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero, Nat.add_zero, putDigits]
      rw [putDigits_outside _ _ _ _ (Or.inl (by omega)), Function.update_self]
      rfl
    · simp only [Fin.val_succ, putDigits]
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (Function.update m dst b.toNat) (dst+1) k

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketSources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open BorderVNP.RoutingISA.CellPacket
open BorderVNP.RoutingISA.CellPacketEncode (packet)
open BorderVNP.CellMacro.Generator (records records_append)

/-- Resolve a box ordinal to its one-copy factors. -/
def factors {Site : Type} (fs : Site → List Factor) : Box Site → List Factor := Sum.elim id fs

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingPrivateViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews CellAddressPhysical Crossing ParseBatchSort
open GeometryFrameEncoding VPVNP.VerifierNetwork

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Stable markers and sites to feed the owned-cell and original-box row producers. -/
noncomputable def privateViews (old : Fin J → Fin s) : Frame σ (Fin (C+(J+C)) × Fin w) :=
  (CellAddressViews.frame F).select fun q =>
    (Fin.addCases (fun c => .inr (.inr (1,c)))
      (Fin.addCases (fun i => .inr (.inl (old i))) (fun c => .inr (.inr (0,c)))) q.1,q.2)

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+
  CellAddresses.suppliedSize N cell c < 2^w)

include net fit

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankShift
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Relocate both ports of one occurrence-routing rule. -/
def Route.shift (r : Route) (off : ℕ) : Route :=
  { r with original := r.original.shift off, compact := r.compact.shift off }

/-- Move every absolute bit address in the record by the owning site's prefix. -/
def Record.shift (r : Record) (off : ℕ) : Record :=
  match r with
  | .zero n w p => .zero n w (p.shift off)
  | .equal n w s t => .equal n w (s.shift off) (t.shift off)
  | .box id base n d => .box id (off+base) n d
  | .profile n s w p rs => .profile n (s.shift off) w p (rs.map (fun r => r.shift off))

end CellSparse

namespace Packing.BankCircuit

open Crossing.Profile.Cell CellSparse
open scoped Classical

variable {R : Type*} [Fintype R] (L : BankLayout R)

end Packing.BankCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Paid

open BankPacket PaidBox CellSparse Word
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ)

/-- Bind the local repeated table to its slot in the merged one-copy directory. -/
def withBoxID (id : ℕ) : Record → Record
  | .box _ base copies stride => .box id base copies stride
  | r => r

variable (x : I w → ℕ)

/-- Numeric tie between a physical canonical cable and its consecutive site-input slice. -/
def bundleTie (r : Fin n) : Record :=
  let copies := x (.inr (.inr (.inl none)))
  .equal copies (w r) ⟨x (.inr (.inr (.inr r))),w r,1⟩
    ⟨x (.inl ()) + start w r * copies,w r,1⟩

end Packing.BankPacket.Paid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryBoxRebase
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Move the box ordinal into its cell-wide interval. All physical wire addresses,
copy counts, strides, selector data and route descriptions stay on the same rows. -/
def Record.rebaseBox (offset : ℕ) : Record → Record
  | .box id base copies stride => .box (offset+id) base copies stride
  | r => r

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalFineView
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FineView

open Crossing CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {A P : Type} {width : A → ℕ} (N : Network D A width)
    (lane : P ↪ Σ a, Fin (width a))

/-- Read a real bit with evidence of its location, clamping an unused lane to zero. -/
noncomputable def fill (s : Σ a, Fin (width a))
    (get : ∀ p : P, lane p = s → Bool) : Bool :=
  if h : ∃ p, lane p = s then get h.choose h.choose_spec else false

variable {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

end Diagonal.ExternalSew.FineView

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSew
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening CellEntries
open scoped Classical BigOperators

variable {D : ℕ} {P Free Cable : Type} [Fintype Cable]

namespace Bundle

variable {width : Cable → ℕ} {N : Network D P (fun _ => 1)} (B : Bundle N Free Cable width)

def localSlot (v : N.Site)
    (z : ∀ e : {e : B.layout.Edge // B.layout.src e = v ∨ B.layout.dst e = v},
      Fin (B.layout.width e.val) → Bool)
    (x : {f : Free // B.layout.attach f = v} → Fin 1 → Bool) :
    (s : Free ⊕ (Bool × (Σ c, Fin (width c)))) → N.attach (B.ports s) = v → Fin 1 → Bool
  | .inl f, h => x ⟨f,h⟩
  | .inr (false,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inl ((B.atEnd c false j).symm.trans h)⟩ j
  | .inr (true,⟨c,j⟩), h => fun _ => z ⟨.inr c,Or.inr ((B.atEnd c true j).symm.trans h)⟩ j

end Bundle
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSiteHooks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Crossing.Profile Crossing.Profile.Cell Shortening Shortening.SeedIntervals
open BankPacket BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (raw : Raw e → ℕ)

/-- The public operands of the seed's origin packet. -/
noncomputable def originWords : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inl ()) i)

/-- The public operands of one actual terminal of the seed. -/
noncomputable def terminalWords (t : Fin D × Bool) : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inr (.inl t)) i)

variable (first : Fin D × Bool)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : S)
variable (cuts : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
variable (hooks : ∀ d, {z : N.Edge // bin z = some (perm d a)} → Bool → Port)
variable (boxes : Fin D × Bool → List (List Factor)) (bank : Fin D × Bool → ℕ → Bool)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w u : ℕ}

/-- The descriptor sort's dense region directly follows the public words and ranks. -/
def descriptorBank (dest p : ℕ) : ℕ := dest+(2^p+2^p)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Actual one-copy private box-directory fragment. -/
noncomputable def metadata (position : e.Entry → ℕ) : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨i,v⟩) => [[PaidBox.tableFactor e position i v]]

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ E : Type*} [Fintype σ] [Fintype E] {s C k w N M : ℕ}

theorem scalar_value {T : Type*} (x : T → Bool) (w n : ℕ) (h : n < 2^w) :
    wordValue x (scalar w n) = n := by simp [scalar,PackedHistogram.fixed_value,Nat.mod_eq_of_lt h]

noncomputable def counts (s C k w : ℕ) (E : Type*) [Fintype E] (n : Fin s → ℕ) :
    Frame (Input s k w E) (Fin C × Fin w) :=
  PackedHistogram.queries (layout (Fin s) (Fin C)) (fun j i => .input (.inl (j,i)))
    (fun j => scalar w (n j)) (fun c => scalar k c.val)

theorem counts_value (n : Fin s → ℕ) (x : Input s k w E → Bool) (owner : Fin s → Fin C)
    (keys : ∀ j, value (fun i => x (.inl (j,i))) = (owner j).val)
    (small : C < 2^k) (fits : ∀ c, total owner n c < 2^w) (c : Fin C) :
    value (fun i => (counts s C k w E n).eval x (c,i)) = total owner n c := by
  have entry (j : Fin s) : n j < 2^w := by
    have h := Finset.single_le_sum (f := fun a : Fin s => if owner a = owner j then n a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (by simpa only [total,ite_true] using h : n j ≤ total owner n (owner j)).trans_lt (fits _)
  let K := fun (j : Fin s) i => (StatementCircuit.Expr.input (.inl (j,i)) : Expr (Input s k w E))
  have hk (j) : wordValue x (K j) = (owner j).val := keys j
  have all (a : ℕ) : (∑ j : Fin s, if wordValue x (K j) = a then wordValue x (scalar w (n j)) else 0) < 2^w := by
    simp only [hk,scalar_value x w _ (entry _)]
    by_cases h : a < C
    · have eqn (j : Fin s) : (owner j).val = a ↔ owner j = ⟨a,h⟩ := ⟨fun he => Fin.ext he,fun he => congrArg Fin.val he⟩
      simpa only [eqn,total] using fits ⟨a,h⟩
    · have no (j : Fin s) : (owner j).val ≠ a := by have := (owner j).isLt; omega
      simp [no]
  have read := queries_value (layout (Fin s) (Fin C)) K (fun j => scalar w (n j)) (fun c => scalar k c.val) x all c
  simpa only [counts,K,hk,scalar_value x w _ (entry _),scalar_value x k c.val (c.isLt.trans small),
    Fin.val_inj,total] using read

noncomputable def ownerBit (z : Owner s C) (j : Fin k) : Expr (Stage s C k w E) :=
  z.elim (fun v => .input (.inl (.inl (v,j)))) (fun c => scalar k c.val j)

noncomputable def prepare (boxes rows : Fin s → ℕ) (C k w : ℕ) (E : Type*) [Fintype E] :=
  (Crossing.parallelFrame (counts _ C k w E boxes) (counts _ C k w E rows)).withInput

noncomputable def emit (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) :
    Schema.Pins N M k w E → Expr (Stage s C k w E)
  | .inl (i,.inl j) => ownerBit (data i).1 j
  | .inl (i,.inr j) => atomBit (data i).2 j
  | .inr (.inl (i,j)) => ownerBit (chunk i) j
  | .inr (.inr x) => .input (.inl (.inr x))

/-- Form all public natural words and all chunk cell keys from the true geometry
labels, upstream scalar operands, and the two counts computed by batched sort. -/
noncomputable def frame (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) : Frame σ (Schema.Pins N M k w E) :=
  ((prepare boxes rows C k w E).step (emit data chunk)).subst up

/-- Each retained word and the source/descriptor owners are values of the actual
shared frames, with only word-capacity and physical location hypotheses. -/
theorem frame_values (up : Frame σ (Input s k w E)) (boxes rows : Fin s → ℕ)
    (data : Fin N → Owner s C × Atom E C) (chunk : Fin M → Owner s C) (x : σ → Bool)
    (owner : Fin s → Fin C) (keys : ∀ i, value (fun j => up.eval x (.inl (i,j))) = (owner i).val)
    (small : C < 2^k) (bf : ∀ c, total owner boxes c < 2^w) (rf : ∀ c, total owner rows c < 2^w)
    (literals : ∀ i n, (data i).2 = .literal n → n < 2^w) :
    let f := frame up boxes rows data chunk
    let args := fun e => value fun j => up.eval x (.inr (.inl (e,j)))
    (∀ i, value (fun j => f.eval x (.inl (i,.inl j))) = ((data i).1.elim owner id).val) ∧
    (∀ i, value (fun j => f.eval x (.inl (i,.inr j))) = (data i).2.eval owner boxes rows args) ∧
    (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
    ∀ y, f.eval x (.inr (.inr y)) = up.eval x (.inr y) := by
  intro f args
  let z := (prepare boxes rows C k w E).eval (up.eval x)
  have own (a : Owner s C) : wordValue z (ownerBit a) = (a.elim owner id).val := by
    cases a with
    | inl i => simpa [ownerBit,wordValue,z,prepare,StatementCircuit.Expr.eval] using keys i
    | inr c => exact scalar_value z k c.val (c.isLt.trans small)
  have vals (i) : wordValue z (atomBit (data i).2) = (data i).2.eval owner boxes rows args := by
    cases h : (data i).2 with
    | literal n => exact scalar_value z w n (literals i n h)
    | field e => simp [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval,args]
    | boxes c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value boxes (up.eval x) owner keys small bf c
    | rows c => simpa [atomBit,wordValue,z,prepare,StatementCircuit.Expr.eval,Atom.eval] using
        counts_value rows (up.eval x) owner keys small rf c
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun y => ?_⟩
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (data i).1)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using vals i)
  · exact (by simpa only [f,frame,Frame.subst_eval,Frame.step_eval,emit,wordValue,z] using own (chunk i))
  · simp [f,frame,emit,prepare,StatementCircuit.Expr.eval]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryLiveOwners
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet

variable {E I Orig Q : Type} {s C : ℕ}

theorem referenceOwners (D : SiteWords.Directory I Orig C) (pin : Orig → Q) :
    (D.referenceRows pin).map Prod.fst = List.finRange C ++
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) ++
      (List.finRange C).flatMap (fun c => List.replicate 4 c) := by
  have hs (i : Fin D.sites.length) : ((D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).map Prod.fst =
      List.replicate (D.boxes D.sites[i.val]).length (D.owner D.sites[i.val]) := by
    simp [SiteWords.Directory.siteReferences,Function.comp_def]
  have sites : (List.ofFn (fun i : Fin D.sites.length => List.replicate (D.boxes D.sites[i.val]).length
      (D.owner D.sites[i.val]))).flatten =
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) := by
    rw [List.flatMap_def]
    exact congrArg List.flatten (List.ofFn_getElem_eq_map D.sites fun i => List.replicate (D.boxes i).length (D.owner i))
  simp only [SiteWords.Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    hs,sites]
  simp only [List.ofFn_eq_map,←List.flatMap_def]
  change (List.finRange C).map id ++ _ ++ _ = _
  rw [List.map_id]
  rfl

/-- The actual evaluated labels are exactly the cell-owner column of the concrete
canonical reference table, including the three initially blank descriptors. -/
theorem Template.chunkLabels_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (pin : Orig → Q) :
    T.chunkLabels.map (Sum.elim owner id) =
      ((T.directory owner args fields).referenceRows pin).map Prod.fst := by
  rw [referenceOwners]
  simp [Template.chunkLabels,Template.directory,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySpanShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- Sum of public word lengths of all preceding sites and the preceding boxes at
this site. It counts the global source columns after the two-word cell headers. -/
def Directory.boxOffset (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) :=
  C*2 + ((D.sites.take i.val).map fun s => (boxWords (D.boxes s)).length).sum +
    (boxWords ((D.boxes D.sites[i.val]).take j.val)).length

/-- Index of the record-list count in the global unsorted public word stream. -/
def Directory.countOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + c.val

/-- First raw word of the report for the specified cell. -/
def Directory.reportOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + C +
    (D.sites.map fun s => ((D.rows s).flatMap record).length).sum +
    (((List.finRange C).take c.val).map fun a => (fieldList vector (D.reports a)).length).sum

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankLocationBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep ParseBatchSort VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressPhysical CellAddresses
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev N := (output e p bin perm positive first q).layout

variable {n s k u C d h w : ℕ} (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k)
variable (seed : S ↪ Fin n) (portID : P ↪ Fin u)
variable (cell : (N e p bin perm positive first q).Site → Fin C)
variable (aux : (N e p bin perm positive first q).Site → ℕ)
variable {τ : Type*} [Fintype τ] (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w τ)
variable (boxCount : Fin (siteCapacity e s n) → Fin w → τ)
variable (countPin : S × Option (Fin e.count) × Fin w → τ)
variable {x : τ → Bool} (rep : Represents (N e p bin perm positive first q) cell aux
  (siteRows e p oldSite seed) (outputRows e p bin perm positive first q oldEdge seed) portID F x)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryMerge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

variable {ι : Type*}

/-- Combine the ordered site table fragments and wiring fragments into the input of one
cell. The public rows contain the final ordinals of their private box tables. -/
def Directory.mergeSites (sites : List ι) (tables : ι → List (List Factor))
    (rows : ι → List Record) (reports : List (List ℕ)) : Directory :=
  ⟨sites.flatMap tables,sites.flatMap rows,reports⟩

namespace Directory

/-- Resolve the site rows against the actual final table ordering. -/
def resolvedRows (tables : List (List Factor)) (rs : List Record) : List BoxBlock :=
  (⟨tables,rs,[]⟩ : Directory).blocks

end Directory

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankMergeCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open CellSparse BankPacket Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

def resolve (boxes : List (List Factor)) : Record → Option BoxBlock
  | .box id base copies stride => some ⟨base,copies,stride,boxes.getD id []⟩
  | _ => none

/-- The runtime operands name the site's own one-copy table in the merged list.
At paid sites they also carry the multiplicity of the selected histogram. -/
def ResolvedOperands (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (h : Fin e.count → ℕ) : (v : TemplateSite e) → ((format e first v).1 → ℕ) → Prop
  | .inl _, _ | .inr (.inl _), _ => True
  | .inr (.inr ⟨i,v⟩), x =>
    boxes.getD (x (.inr (.inl ()))) [] = [PaidBox.tableFactor e position i v] ∧
      x (.inr (.inr (.inl none))) = h i

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedTieCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
  (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (v : p.layout.Site)

noncomputable abbrev L := (output e p bin perm positive first q).layout
noncomputable abbrev selected := (partition p.layout bin perm m).selected

/-- The live wire IDs tied to the inherited slab at this old site. -/
abbrev TiedWires := {c : (L e p bin perm positive first q).Edge //
  gathered e p bin perm positive first q (.inl v) c ∧
    ((L e p bin perm positive first q).src c = .inl v ∨ (L e p bin perm positive first q).dst c = .inl v)}

noncomputable def toTie (z : Incident p.layout v × Band D) :
    TiedWires e p bin perm positive first q v :=
  let wire := oldBandWire e p bin perm positive first q v z.1 z.2
  ⟨wire.val,by
    dsimp only [wire]
    unfold oldBandWire
    split
    · split
      · exact trivial
      · assumption
    · exact trivial,wire.property⟩

/-- Every distinct old cable–band pair names exactly one tied physical successor
wire at this site, including empty bands and the source side of a cut loop. -/
noncomputable def tiedWiresEquiv : (Incident p.layout v × Band D) ≃ TiedWires e p bin perm positive first q v := by
  apply Equiv.ofBijective (toTie e p bin perm positive first q v)
  constructor
  · intro s t h
    apply oldBandWire_injective e p bin perm positive first q v
    exact Subtype.ext (congrArg (fun z : TiedWires e p bin perm positive first q v => z.val) h)
  · rintro ⟨wire,hok,hat⟩
    rcases wire with (c | c) | c | z
    · have hs : p.layout.src c.val.1 = v := by
        rcases hat with hs | hd
        · exact Sum.inl.inj hs
        · cases hd
      refine ⟨(⟨c.val.1,Or.inl hs⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_left hs]
      rfl
    · have hd : p.layout.dst c.val.1 = v := by
        rcases hat with hd | h
        · exact Sum.inl.inj hd
        · cases h
      have hs : p.layout.src c.val.1 ≠ v := hok
      refine ⟨(⟨c.val.1,Or.inr hd⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∈ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_left hmem,dite_eq_right hs]
      rfl
    · have hinc : p.layout.src c.val.1 = v ∨ p.layout.dst c.val.1 = v :=
        hat.imp Sum.inl.inj Sum.inl.inj
      refine ⟨(⟨c.val.1,hinc⟩,c.val.2),Subtype.ext ?_⟩
      have hmem : (c.val.1,c.val.2) ∉ selected (m := m) p bin perm := c.property
      simp only [toTie,oldBandWire,dite_eq_right hmem]
      rfl
    · exact False.elim hok

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPaidState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.PaidSite

open Crossing CellSparse PaidBox
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ) (c incoming : ℕ) (starts : Fin n → ℕ)

/-- Every canonical incoming bundle lies in the site's current incidence area. -/
def Room : Prop := ∀ r, starts r + c*w r ≤ incoming

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)

end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldRuns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

/-- The interval descriptions really cover the complete partial input map. -/
structure Covers {old next : ℕ} (runs : List Interval) (read : Fin old → Option (Fin next)) : Prop where
  oldFit : ∀ p ∈ runs, p.oldStart+p.width ≤ old
  newFit : ∀ p ∈ runs, ∀ j, p.source = some j → j+p.width ≤ next
  agrees : ∀ p ∈ runs, ∀ i < p.width, ∀ k : Fin old, k.val = p.oldStart+i →
    (read k).map Fin.val = p.source.map (·+i)
  covers : ∀ k : Fin old, ∃ p ∈ runs, ∃ i < p.width, k.val = p.oldStart+i

theorem start_mono {α : Type*} [DecidableEq α] (label : ℕ → α) : Monotone (start label) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := start_le label k
  rw [start]
  split <;> omega

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSewnFragmentSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open ParseBatchSort

/-- The enable and source-presence flags, followed by the four physical words. -/
abbrev Column (w : ℕ) := Bool ⊕ (Fin 4 × Fin w)

/-- The sparse physical rectangle with one slot for each possible fragment. -/
abbrev Pin (n w : ℕ) := Fin n × Column w

/-- A genuine fragment carries its site owner and its partial interval map. -/
structure Parsed where
  /-- Public ordinal of the site owning the predecessor interval. -/
  site : ℕ
  /-- Predecessor range and its partial translation into the new incidence word. -/
  run : Interval

/-- The scalar represented by one physical field. -/
def word {w : ℕ} (x : Column w → Bool) (k : Fin 4) : ℕ := value (fun j => x (.inr (k,j)))

/-- Decode one slot, interpreting its source word only on a sourced row. -/
def parseRow {w : ℕ} (x : Column w → Bool) : Parsed :=
  ⟨word x 0,⟨word x 1,word x 2,if x (.inl true) then some (word x 3) else none⟩⟩

/-- Enable bit of one slot of the fixed physical rectangle. -/
def active {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := x (i,.inl false)

/-- The site, old interval and optional new source stored at one physical slot. -/
def parse {n w : ℕ} (x : Pin n w → Bool) (i : Fin n) := parseRow (fun j => x (i,j))

/-- The true input list in physical order. -/
def list {n w : ℕ} (x : Pin n w → Bool) : List Parsed :=
  (List.finRange n).filterMap fun i => if active x i then some (parse x i) else none

/-- Consecutive fragments of the same site continue either a clamp or a translation. -/
def Parsed.compatible (a b : Parsed) : Prop :=
  a.site = b.site ∧ a.run.oldStart+a.run.width = b.run.oldStart ∧ a.run.source.map (·+a.run.width) = b.run.source

instance (a b : Parsed) : Decidable (a.compatible b) := by unfold Parsed.compatible; infer_instance

/-- Merge two continuing partial translations into the left-hand descriptor. -/
def Parsed.join (a b : Parsed) : Parsed := ⟨a.site,⟨a.run.oldStart,a.run.width+b.run.width,a.run.source⟩⟩

/-- Prepend a physical fragment to an already coalesced chronological list. -/
def prepend (a : Parsed) : List Parsed → List Parsed
  | [] => [a]
  | b::bs => if a.compatible b then a.join b::bs else a::b::bs

/-- The chronological list of maximal partial translations. -/
def coalesce (xs : List Parsed) : List Parsed := xs.foldr prepend []

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteSewnFieldRunCount
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open scoped Classical

theorem start_eq_of_constant {α : Type*} [DecidableEq α] (label : ℕ → α) (i j : ℕ) (hij : i ≤ j)
    (same : ∀ k, i ≤ k → k ≤ j → label k = label i) : OAI.Computability.BorderVNP.Packing.SewnField.start label j = OAI.Computability.BorderVNP.Packing.SewnField.start label i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h : label (j+1) = label j := (same _ (by omega) le_rfl).trans (same _ hij (by omega)).symm
    rw [OAI.Computability.BorderVNP.Packing.SewnField.start,ite_eq_left h]
    exact ih fun k hl hr => same k hl (by omega)

end Packing.SewnField

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryBroadcastRAM
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM VPVNP.VerifierNetwork Packing TeamContraction JointHeader
open DiagonalResidueRAM (word word_val)
open RoutingISA (readings)

variable {R d w reserve : ℕ}

/-- Read the first auxiliary field of the evaluation header from the actual RAM. -/
def profileRAM (m : Memory w) (base : ℕ) (i : Fin reserve) : Bool :=
  decide ((m (base+1+i.val)).val = 1)

variable {K T : ℕ} {A : ℕ → Type*} {W G : ℕ → Type} [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
  {σ : Type*} [Fintype σ]
  (bottom : A 0) (epoch : ∀ j, (Fin K → A j) → ProfileSum (A (j+1)))
  (C : Codec (outerSystem T epoch) G) (rep : Represents A W) (step : Steps K T W G)
  (correct : LocalCorrect C rep step) (f : Frame σ (W 0)) (x : σ → Bool) (hx : rep 0 (f.eval x) bottom)
  (width : ℕ → ℕ) (order : ∀ j, G j ≃ Fin (width j)) (fit : broadcastWidth K width T ≤ reserve)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

/-- Physical word addresses of the varying public profile pins. -/
def profileSources (f : BroadcastFrame) {reserve : ℕ} (i : Fin reserve) := f.dst+1+i.val

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryRegroup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

/-- Gather each chronological row piece at its real final site. Anchors occur
in increasing final site order and all other public sections retain their slots. -/
def Directory.regroup (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) : Directory (Fin s) Orig C :=
  {D with rows := fun a => (owned a anchor D.sites).flatMap D.rows}

/-- Erasing the site key gives exactly the original chronological word stream. -/
theorem Directory.recordPieces_words (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    (D.recordPieces anchor).map Prod.snd = D.recordRows := by
  simp [Directory.recordPieces,Directory.recordRows,siteRows,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse BankPacket Word

/-- Execute the relocation designated for one stored word. -/
def Kind.move (offset boxOffset : ℕ) : Kind → ℕ → ℕ
  | .plain,n => n
  | .bitAddress,n => offset+n
  | .boxID,n => boxOffset+n

/-- All stored site blocks carry their own relocation information, independent of which
final cell receives the site. -/
def Site.markedWords (s : Site) := s.rows.flatMap marked

variable {I : Type*}

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWordCircuit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Word ParseBatchSort VPVNP.VerifierNetwork PackedHistogram
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

theorem zero_value {w : ℕ} : value (fun _ : Fin w => false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa only [value,Bool.toNat_false,zero_mul,zero_add] using ih

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArena
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

/-- The bounds between the actual computation, singleton bits, vertex triples,
public tables, and ordered streams hold for all dimensions and lengths. -/
theorem Layout.separated (l : Layout) :
    l.packetEnd+8+l.h = l.singleBank ∧ l.singleBank ≤ l.vertexBase ∧
    l.vertexBase+3*l.vertexCap = l.publicBase ∧ l.publicBase ≤ l.pairBase ∧
    l.pairBase+l.header.d^2*l.pairStride = l.cellBank ∧ l.cellBank ≤ l.stop := by
  refine ⟨rfl,Nat.le_add_right ..,rfl,?_,rfl,Nat.le_add_right ..⟩
  simp only [pairBase,TableLayout.reserveEnd,records,hostDirectory,pairDirectory,ownerBase,teamTotals,
    groupWeights,powerBase,ordinalBase,widthBase,dataMean,cableMean,demands,nodes,heads,Nat.add_assoc]
  exact Nat.le_add_right ..

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end



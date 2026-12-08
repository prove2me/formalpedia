-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozenStart_reads
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:50:13.93696+00:00
-- url     : https://prove2.me/submissions/73b1da80-2ef8-48ac-ab42-f4e03d57dadb

import Mathlib
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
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
-- OAI.Computability.BorderVNP.PackedInheritedEndpointViews
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Recover a constant word from its public pins. -/
theorem constPins_value {σ : Type*} [Fintype σ] (x : σ → Bool) (w a : ℕ) (fit : a < 2^w) :
    value ((constants σ).eval x ∘ constPins w a) = a := by
  rw [constants_eval]
  exact (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBottomRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Bottom

open CellSparse ParseBatchCounts ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {V : Type} [Fintype V] (rows : V → List Record) (holes width : ℕ)

variable {d : ℕ} (id : V ↪ Fin (2^d))

/-- Every physical pin has exactly its frozen value on every input to this leaf frame. -/
theorem frame_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (frame rows holes width id).eval x = assignment rows holes width id := by
  funext z
  simp only [frame,Frame.select_eval,Frame.step_eval]
  rfl

private theorem read_fields (fit : Fits rows width) (r : Row rows holes) :
    (schema rows holes width).read (assignment rows holes width id) r = fields rows holes r := by
  have room (z) (hz : z ∈ fields rows holes r) : z.2 < 2^width := by
    rcases r with ⟨v,i⟩ | h
    · exact fit v _ (List.getElem_mem _) z hz
    · simp [fields] at hz
  apply List.ext_getElem
  · simp [Schema.read,schema]
  · intro j hj hk
    simp only [Schema.read,schema,List.getElem_ofFn,assignment]
    change (((fields rows holes r).map Prod.fst)[j]'(by simpa using hk),value ((numberWords width).symm
      (Fin.ofNat (2^width) (fields rows holes r)[j].2))) = _
    rw [List.getElem_map,value_encode,Fin.val_ofNat,Nat.mod_eq_of_lt (room _ (List.getElem_mem hk))]

omit [Fintype V] in
private theorem live_owner (v : V) (i : Fin (rows v).length) :
    owner (assignment rows holes width id) (.inl ⟨v,i⟩) = (id v).val :=
  value_encode (id v)

private theorem at_siteRows (fit : Fits rows width) (u v : V) :
    (siteRows rows holes u).filterMap (fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none) =
    if u=v then (rows v).map marked else [] := by
  by_cases he : u=v
  · subst u
    simp only [siteRows,List.filterMap_map,Function.comp_def,assignment,live_owner,read_fields rows holes width id fit,
      fields,and_self,ite_true]
    rw [List.filterMap_eq_map_iff_forall_eq_some.mpr (fun _ _ => rfl)]
    simp only [← List.ofFn_eq_map,List.ofFn_getElem_eq_map]
  · have hn : (id u).val ≠ (id v).val := fun e => he (id.injective (Fin.ext e))
    simp [siteRows,List.filterMap_map,assignment,live_owner,hn,he]

/-- Reading the live rows by owner recovers the original public site-local list,
including exact numeric words, tag positions, empty sites and unused reservations. -/
theorem atSite (fit : Fits rows width) (v : V) :
    (schema rows holes width).atSite (assignment rows holes width id) (id v).val = (rows v).map marked := by
  let pick := fun r => if assignment rows holes width id (.inl (r,.inl ())) ∧
      owner (assignment rows holes width id) r = (id v).val then some ((schema rows holes width).read
      (assignment rows holes width id) r) else none
  have skip : ((List.finRange holes).map Sum.inr).filterMap pick = [] := by
    simp [pick,List.filterMap_map,assignment]
  have hflat (vs : List V) :
      (vs.flatMap (siteRows rows holes)).filterMap pick =
        vs.flatMap (fun u => if u=v then (rows v).map marked else []) := by
    induction vs with
    | nil => rfl
    | cons u vs ih => simp only [List.flatMap_cons,List.filterMap_append,at_siteRows rows holes width id fit u v,ih,pick]
  change (((siteList (V := V)).flatMap (siteRows rows holes) ++ (List.finRange holes).map Sum.inr).filterMap pick) = _
  rw [List.filterMap_append,skip,List.append_nil,hflat]
  have nd : (siteList (V := V)).Nodup := List.nodup_ofFn.mpr (Fintype.equivFin V).symm.injective
  have mem : v ∈ siteList (V := V) := List.mem_ofFn.mpr ⟨(Fintype.equivFin V) v,Equiv.symm_apply_apply ..⟩
  exact (flat_single _ v (fun _ => (rows v).map marked) nd).trans (ite_eq_left mem)

/-- The actual frame satisfies the frozen-tape interface at birth, before any
adaptive parallel placement or shortening step. -/
theorem image {σ : Type*} [Fintype σ] (fit : Fits rows width) (x : σ → Bool)
    (states : V → Site) (same : ∀ v, (states v).rows = rows v) :
    (schema rows holes width).Image ((frame rows holes width id).eval x) (id.trans Fin.valEmbedding) states := by
  rw [frame_eval]
  constructor
  · intro r _ active
    rcases r with ⟨v,i⟩ | h
    · exact ⟨v,live_owner rows holes width id v i⟩
    · cases active
  · intro v
    rw [same]
    exact atSite rows holes width id fit v

end Packing.Inherited.FrozenTape.Bottom

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBoxLocality
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)

private theorem rowEnd (r : Row N v) :
    oneStart N edges ports v r + rowWidth N v r ≤ incoming N v := by
  cases r with
  | inl z => exact wireEnd_le N edges ports v z
  | inr z => exact portEnd_le N edges ports v z

private theorem wideEnd (copies : ℕ) (r : Row N v) :
    wideStart N edges ports v copies r + copies * rowWidth N v r ≤ incoming (wide N copies) v := by
  cases r with
  | inl z => exact wireEnd_le (wide N copies) edges ports v z
  | inr z => exact portEnd_le (wide N copies) edges ports v z

end Packing.BottomRepeat

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports BottomRepeat Inherited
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
variable (capFine capReport : ℕ)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedExtent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- No live endpoints touch a row outside the image of the physical site table.
The virtual scan returns a zero incidence sum there. -/
theorem incoming_hole {x : σ → Bool} (h : Views.EndpointData N F siteID edgeID portID x)
    (fit : ∀ v, incoming N v < 2^w) (i : Fin s) (hi : i ∉ Set.range siteID) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j)) = 0 := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (Views.fields F)
    (OAI.Computability.BorderVNP.Packing.Inherited.Views.virtual_rep N F siteID edgeID portID h) (OAI.Computability.BorderVNP.Packing.Inherited.Views.capacity N siteID fit) i 2
  have outside (v : N.Site) : siteID v ≠ i := fun he => hi ⟨v,he⟩
  let : IsEmpty (N.InsideEdge siteID i) := ⟨fun z => outside _ z.property.1⟩
  let : IsEmpty (Supplied N siteID i) := ⟨fun z => by
    rcases z with e | p
    · exact e.property.elim (outside _) (outside _)
    · exact outside _ p.property⟩
  simpa [Views.frame,guessedSize,siteSize,suppliedSize] using hv

variable (work : Frame σ (Fin s × Fin w))

/-- The incidence scan and extent addition produce a hole-free row image of
the full current site bank, including self-loops and external ports. -/
theorem extent_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Fin w))
    (hf : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,j)) = a+b) :
    Covers siteID (fun v => (state v).size) f x := by
  have fit (v : N.Site) : incoming N v < 2^w := by
    rw [← hin v]
    exact (Nat.le_add_left _ _).trans_lt (room v)
  constructor
  · intro v
    have h := hf (siteID v)
    dsimp only at h
    rw [old.live,Views.input_size N F siteID edgeID portID rep fit,← hin v] at h
    exact h (room v)
  · intro i hi
    have h := hf i
    dsimp only at h
    rw [old.hole i hi,incoming_hole N F siteID edgeID portID rep fit i hi,Nat.zero_add] at h
    exact h (Nat.two_pow_pos _)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork Word

open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : Fields s m n C d k w σ) (work : Frame σ (Fin s × Fin w))

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Live and vacant words of both columns agree with the actual sparse site
program and physical endpoints. -/
theorem directory_covers {x : σ → Bool} (rep : Views.EndpointData N F siteID edgeID portID x)
    (state : N.Site → Site) (hin : ∀ v, (state v).incoming = incoming N v)
    (old : Covers siteID (fun v => (state v).work) work x) (room : ∀ v, (state v).size < 2^w)
    (f : Frame σ (Fin s × Bool × Fin w)) (hw : ∀ i j, f.eval x (i,false,j) = work.eval x (i,j))
    (he : ∀ i, let a := value (fun j => work.eval x (i,j))
      let b := value (fun j => (Views.frame F).eval x (.inr (.inr (2,i)),j))
      a+b < 2^w → value (fun j => f.eval x (i,true,j)) = a+b) :
    Covers siteID (fun v => (state v).work) (column f false) x ∧
      Covers siteID (fun v => (state v).size) (column f true) x := by
  constructor
  · constructor
    · intro v; simpa only [column,Frame.select_eval,hw] using old.live v
    · intro i hi; simpa only [column,Frame.select_eval,hw] using old.hole i hi
  · exact extent_covers N F siteID edgeID portID work rep state hin old room (column f true)
      (by simpa only [column,Frame.select_eval] using he)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing BottomRepeat BottomReports InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D s m n C d k w : ℕ} {A : Type} [Fintype A] {bits : A → ℕ} (N : Network D A bits)

/-- Grouping all copies scales the true incoming area by their multiplicity. -/
theorem incoming_wide (copies : ℕ) (v : N.Site) : incoming (wide N copies) v = copies*incoming N v := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

variable {σ : Type*} [Fintype σ] (occupied : Fin s → Bool)

variable (F : Fields s m n C d k w σ) (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : A ↪ Fin n)
variable (copies capFine capReport : ℕ)
local notation3 (prettyPrint := false) "G₀" => wide N copies
local notation3 (prettyPrint := false) "prefix" => copies*(capFine+capReport)
local notation3 (prettyPrint := false) "stride" v => bottomStride (capFine+incoming N v) capReport

/-- The computed original work table agrees with the repeated program for
every opaque factor list, using the true grouped endpoint pins. -/
theorem bottom_covers (x : σ → Bool)
    (rep : Views.EndpointData (wide N copies) F site edge port x)
    (mask : ∀ i, occupied i = true ↔ i ∈ Set.range site)
    (boxes : N.Site → List CellSparse.Factor)
    (room : ∀ v, copies * bottomStride (capFine+incoming N v) capReport < 2^w) :
    let f := (exists_extent F (bottomPad occupied w (copies*(capFine+capReport)))).choose
    Covers site (fun v => (bornWith N edge port v copies capFine (stride v) (boxes v)).work) f x := by
  intro f
  let pad := bottomPad (σ := σ) occupied w prefix
  let temp (v : N.Site) : Site := ⟨prefix,incoming G₀ v,[],[]⟩
  have total (v : N.Site) : (temp v).size = copies * stride v := by
    simp only [temp,Site.size,incoming_wide,bottomStride]
    ring
  have hpad : Covers site (fun v => (temp v).work) pad x := by
    constructor
    · intro v
      have hv := (mask (site v)).mpr ⟨v,rfl⟩
      have fit : prefix < 2^w := (Nat.le_add_right prefix (incoming G₀ v)).trans_lt ((total v).trans_lt (room v))
      simpa only [pad,bottomPad,Frame.select_eval,hv,ite_true,temp,Function.comp_def] using
        constPins_value x w prefix fit
    · intro i hi
      have hn : occupied i = false := Bool.eq_false_iff.mpr (fun h => hi ((mask i).mp h))
      simpa only [pad,bottomPad,Frame.select_eval,hn,Bool.false_eq_true,ite_false,Function.comp_def] using
        constPins_value x w 0 (Nat.two_pow_pos w)
  have h := extent_covers G₀ F site edge port pad rep temp (fun _ => rfl) hpad
    (fun v => (total v).trans_lt (room v)) f ((exists_extent F pad).choose_spec.2 x)
  constructor
  · intro v; exact (h.live v).trans (total v)
  · exact h.hole

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBottomBoxScalars
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomRepeat

open Crossing Inherited CellSparse
open scoped Classical

variable {D qe qa : ℕ} {A : Type} [Fintype A] {width : A → ℕ}
variable (N : Network D A width) (edges : N.Edge ↪ Fin qe) (ports : A ↪ Fin qa) (v : N.Site)
variable (copies capFine stride : ℕ) (box : List Factor)
local notation "s₀" => bornWith N edges ports v copies capFine stride box

/-- Every native frozen integer is controlled by the total bank size, the
one-copy stride, the number of copies and the fixed box opcode tag. -/
theorem bornWith_scalarBound (fits : capFine+incoming N v ≤ stride) :
    (s₀).ScalarBound (max 2 (max copies (max stride (s₀).size))) := by
  intro a ha
  obtain ⟨r,hr,ha⟩ := List.mem_flatMap.mp ha
  simp only [Site.rows,bornWith,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.singleton_append,List.mem_cons] at hr
  change a.2 ≤ max 2 (max copies (max stride (copies*stride+incoming (wide N copies) v)))
  rcases hr with rfl | hr
  · change a ∈ [(.plain,2),(.boxID,0),(.bitAddress,0),(.plain,copies),(.plain,stride)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
  · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    have he := OAI.Computability.BorderVNP.Packing.BottomRepeat.rowEnd N edges ports v z
    have hw := OAI.Computability.BorderVNP.Packing.BottomRepeat.wideEnd N edges ports v copies z
    change a ∈ [(.plain,1),(.plain,copies),(.plain,rowWidth N v z),
      (.bitAddress,capFine+oneStart N edges ports v z),(.plain,stride),(.plain,1),
      (.bitAddress,copies*stride+wideStart N edges ports v copies z),(.plain,rowWidth N v z),(.plain,1)] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end Packing.BottomRepeat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalEndpointFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Crossing Shortening.PublicEndpoints Packing.CellAddressCircuit Packing.Inherited.Views
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D V E n k w : ℕ} {P B σ : Type*} {bits : P → ℕ} [Fintype σ]
variable (vf : V ≤ 2^k) (read : Inputs B V E k w → σ) (host width : Fin n → ℕ)

/-- Endpoint readiness is inherited from the true public rows, independently
of any auxiliary-width invariant. -/
theorem named_endpoints (N : Network D P bits) (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E)
    (dummy : Fin E → N.Site) (port : P ↪ Fin n) (x : σ → Bool)
    (names : Shortening.PublicEndpoints.Represents N site edge dummy (x ∘ read))
    (addr : ∀ p, host (port p) = (site (N.attach p)).val)
    (sizes : ∀ p, width (port p) = bits p) (fits : ∀ i, width i < 2^w)
    (holes : ∀ i ∉ Set.range port, width i = 0) :
    EndpointData N (endpointFields vf read host width) site edge port ((constants σ).eval x) := by
  have location (e : N.Edge) (side : Bool) :
      value (fun j => x (read (.inr (edge e,.inr (side,j))))) =
        (site (if side then N.src e else N.dst e)).val :=
    (names.addresses _ _).trans (congrArg Fin.val (OAI.Computability.BorderVNP.Shortening.PublicEndpoints.storedSite_occupied ..))
  constructor
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e true
  · intro e
    simpa [endpointFields,Function.comp_def,constants_eval] using location e false
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,
      ParseRecords.bigValue_testBit,Fin.castLEEmb_apply,Fin.val_castLE]
    rw [addr,Nat.mod_eq_of_lt ((site (N.attach p)).isLt.trans_le vf)]
  · intro e
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths (edge e)).trans (Packing.Names.width_slot N edge dummy e)
  · intro p
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits _),sizes]
  · intro i hi
    simpa only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inl] using
      (names.widths i).trans (Packing.Names.unused_row N edge dummy i hi).2.2
  · intro i hi
    simp only [endpointFields,Function.comp_def,constants_eval,Sum.elim_inr,id_eq,ParseRecords.bigValue_testBit]
    rw [Nat.mod_eq_of_lt (fits i),holes i hi]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBottomSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Seed

open Crossing Cover DeckGrid CellSparse BottomRepeat BottomReports InheritedBank Diagonal.ExternalSew
open scoped Classical
variable {D q depth : ℕ} (n r : ℕ)
local notation "V₀" => Fin q → Deck (depth+2)

attribute [local instance] publicDeckEq
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

variable {qe qa : ℕ} (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)
local notation "G₀" => layout n r order position
local notation "S₀" => seedSiteCapacity n r q depth
local notation "K₀" => seedBoxCapacity n r q depth (Fintype.card (Direction q))

private theorem attached_card (c : V₀) : Fintype.card (Attached G₀ c) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨order.symm c,order.apply_symm_apply _⟩,fun j => Subtype.ext
    (order.injective (j.property.trans (order.apply_symm_apply c).symm))⟩

/-- Repetition scales the entire canonical incoming slab by the number of
copies, including local loops and zero-width inputs. -/
theorem incoming_wide (c : V₀) : incoming (wide G₀ copies) c = copies*incoming G₀ c := by
  rw [incoming_eq_widths,incoming_eq_widths,Nat.mul_add]
  unfold incidentWidth portWidth
  rw [Finset.mul_sum,Finset.mul_sum]

/-- The public stride fits the same cap paid by the real private site. -/
theorem stride_le (c : V₀) : stride n r order position c ≤ K₀ := by
  have ha := attached_card n r order position c
  have hi : Fintype.card (Incident G₀ c) ≤ 2*Fintype.card (Direction q) := GridPadding.cayley_ends _ c
  have inc : incoming G₀ c = Fintype.card (Incident G₀ c)*seedChannelWidth n r q depth+
      GridHosts.inputBlockWidth r n q depth := by
    rw [incoming_eq_widths]
    change (∑ _ : Incident G₀ c, seedChannelWidth n r q depth) +
      (∑ _ : Attached G₀ c,GridHosts.inputBlockWidth r n q depth) = _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,ha,one_mul]
  have he := Nat.mul_le_mul_right (seedChannelWidth n r q depth) hi
  unfold stride bottomStride seedBoxCapacity
  rw [inc]
  omega

/-- Every scalar actually present in this site's public frozen tape fits the
published uniform bound, including all bases of empty incidence rows. -/
theorem scalar_le (c : V₀) (u : Record) (hu : u ∈ rows n r order position channels groups copies c)
    (z : Kind × ℕ) (hz : z ∈ marked u) : z.2 ≤ scalarCap n r q depth copies := by
  let d := stride n r order position c
  let s := bornWith G₀ channels groups c copies (3*S₀) d []
  have h := bornWith_scalarBound G₀ channels groups c copies (3*S₀) d [] (Nat.le_add_right _ _)
  have hm : z ∈ s.markedWords := List.mem_flatMap.mpr ⟨u,by simpa [s,bornWith,Site.rows,rows,d] using hu,hz⟩
  have bound := h z hm
  change z.2 ≤ max 2 (max copies (max d (copies*d+incoming (wide G₀ copies) c))) at bound
  have hd := stride_le n r order position c
  have hinc : incoming G₀ c ≤ d := by unfold d stride bottomStride; omega
  rw [incoming_wide] at bound
  have h1 := Nat.mul_le_mul_left copies hd
  have h2 := Nat.mul_le_mul_left copies (hinc.trans hd)
  change z.2 ≤ max 2 (max copies (max K₀ (2*copies*K₀)))
  rw [Nat.mul_assoc]
  change d ≤ K₀ at hd
  change copies*d ≤ copies*K₀ at h1
  omega

local notation "rs₀" => rows n r order position channels groups copies
local notation "C₀" => scalarCap n r q depth copies

/-- A wider common production word can be used by the complete history frame. -/
theorem fits_of_width {width : ℕ} (room : C₀ < 2^width) : Bottom.Fits rs₀ width :=
  fun c u hu z hz => (scalar_le n r order position channels groups copies c u hu z hz).trans_lt room

end Packing.Inherited.FrozenTape.Seed

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover GridPlacement BottomReports BottomGridBank Inherited Inherited.FrozenTape
open Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)

local notation "site₀" => fun c => W.seedBorn position code sites edges ports channels groups c copies
local notation "rs₀" => Seed.rows n r order position channels groups copies

/-- The native site's public history consists exactly of the static deck-grid
rows, with no dependence on its opaque one-copy description. -/
theorem seedBorn_frozen_rows (c : Fin q → Deck (depth+2)) :
    ((site₀) c).rows = rs₀ c := by
  simp only [seedBorn,born,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.singleton_append]
  rfl

/-- The bottom leaf frame fits directly into a caller's wider common word
format and satisfies the complete frozen-directory image on that format. -/
theorem seedBorn_frozen_image_at_width {σ : Type*} [Fintype σ] {ownerWidth width : ℕ}
    (id : (Fin q → Deck (depth+2)) ↪ Fin (2^ownerWidth)) (holes : ℕ) (x : σ → Bool)
    (room : Seed.scalarCap n r q depth copies < 2^width) :
    (Bottom.schema rs₀ holes width).Image ((Bottom.frame rs₀ holes width id).eval x)
      (id.trans Fin.valEmbedding) (site₀) :=
  Bottom.image rs₀ holes width id (Seed.fits_of_width n r order position channels groups copies room)
    x (site₀) (W.seedBorn_frozen_rows position code sites edges ports channels groups copies)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkTransport
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Cover PackedHistoryCircuit.Normalized VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {V w : ℕ} {σ : Type*} [Fintype σ] {N : Type*}

/-- A second circuit reads the same named word when each corresponding bit
agrees on the actual assignment. Both live and unused row facts transfer. -/
theorem Covers.of_bits {τ : Type*} [Fintype τ] {name : N ↪ Fin V} {width : N → ℕ}
    {f : Frame σ (Fin V × Fin w)} {g : Frame τ (Fin V × Fin w)} {x : σ → Bool} {y : τ → Bool}
    (hf : Covers name width f x) (hg : ∀ i j, g.eval y (i,j) = f.eval x (i,j)) : Covers name width g y := by
  constructor
  · intro v; simpa only [hg] using hf.live v
  · intro i hi; simpa only [hg] using hf.hole i hi

variable {D lev E : ℕ} {K P : Type} {bits : P → ℕ} {p saved : PlacedPack D P bits K (Cube D) lev}
variable {fin fin' : Fintype P} (dir : Directory p V E) (names : Directory saved V E)
variable (eq : saved = p.dense dir.cables) (named : HEq names dir.dense)
variable (installed : @Site.Programs D P fin bits p.pack.layout) (f : Frame σ (Fin V × Fin w)) (x : σ → Bool)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.BottomPrep

open Crossing CellAddressCircuit CellAddressViews BottomRepeat BottomReports
open Shortening.PublicEndpoints PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open scoped Classical

variable {V E n w : ℕ} {σ Geo Data : Type} [Fintype σ] [Fintype Geo]
    (geom : Frame σ Geo) (read : Inputs Data V E w w → Geo) (ports : Ports n)
    (fits : V ≤ 2^w) (occupied : Fin V → Bool) (copies fine report : ℕ)

/-- All unaugmented words come from the same original seed initializer. -/
theorem frame_geometry (x : σ → Bool) :
    (frame geom read ports fits occupied copies fine report).eval x ∘ Sum.inl = geom.eval x := by
  funext j
  simp [frame]

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (port : P ↪ Fin n)
    (boxes : N.Site → List CellSparse.Factor)
local notation3 (prettyPrint := false) "birth" v => bornWith N edge port v copies fine (bottomStride (fine+incoming N v) report) (boxes v)

/-- At each occupied row the two actual gate words are the size fields of the executable
repeated box with its own private factors. Both columns evaluate to zero in every hole. -/
theorem frame_covers (x : σ → Bool)
    (ready : Represents (wide N copies) site edge dummy (geom.eval x ∘ read))
    (header : ports.Reads (wide N copies) site port) (width : ∀ j, ports.width j < 2^w)
    (mask : ∀ j, occupied j = true ↔ j ∈ Set.range site)
    (room : ∀ v, (birth v).size < 2^w) (b : Bool) :
    Covers site (fun v => if b then (birth v).size else (birth v).work) (assignedColumn b)
      ((frame geom read ports fits occupied copies fine report).eval x) := by
  let x₀ := geom.eval x
  let y := (constants Geo).eval x₀
  let fld := fields read ports fits
  let wrk := work read ports fits occupied copies fine report
  let both := widths read ports fits occupied copies fine report
  have rep := TerminalCells.named_endpoints fits read ports.host ports.width (wide N copies) site edge dummy port x₀
    ready header.attach header.size width header.hole
  have wr := bottom_covers N occupied fld site edge port copies fine report y rep mask boxes
    (fun v => (Nat.le_add_right _ _).trans_lt (room v))
  have ⟨_,hw,he⟩ := (exists_directory fld wrk).choose_spec
  have h := directory_covers fld wrk (wide N copies) site edge port rep (fun v => birth v)
    (fun _ => rfl) wr room both (hw y) (he y)
  have ev (c : Bool) (i : Fin V) (j : Fin w) :
      (assignedColumn c).eval ((frame geom read ports fits occupied copies fine report).eval x) (i,j) =
        (column both c).eval y (i,j) := by
    simp [assignedColumn,frame,column,both,y,x₀]
  cases b
  · exact h.1.of_bits (ev false)
  · exact h.2.of_bits (ev true)

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.PhysicalEpochs Packing.DeckGrid
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction Shortening.PreparedBins
open Shortening.PublicCapacity Shortening.Adaptive
open VPVNP.VerifierNetwork (Frame)
open scoped Classical
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge) (d : ℕ)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ) {w : ℕ}

local notation "axes" => Fintype.card (Cube D)
local notation "N" => seedBundle G axes d order position copies
local notation "B" => SelectedSchedule.boundary S (d+1)

local notation "O" => Pins S (d+1) B w

private theorem rowNumbers {D : ℕ} {P : Type} {K : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {s s' : Shape} (hs : s' = s) (rows : Rows s p.layout) :
    (∀ v, ((returnedRows (p := p) hs rows).site v).val = (rows.site v).val) ∧
    (∀ a, ((returnedRows (p := p) hs rows).edge a).val = (rows.edge a).val) := by
  subst s'; exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- The row of an exterior block is its original tile ordinal. The cable row is the
row-major pair of its source tile ordinal and its physical Cayley direction. -/
theorem seedState_rows (table : (N).Tables K) (words : O 0 → Bool) :
    let a := seedState S G d order position copies table words
    (∀ i, (a.rows.site (a.pack.layout.attach i)).val = i.val) ∧
    (∀ z : (N).Edge, (a.rows.edge z).val =
      (finProdFinEquiv (order.symm z.1,Fintype.equivFin (Direction axes) z.2)).val) := by
  intro a
  have ids := rowNumbers (Pack.mk N table) (gridShape_zero S d) (groupedGridRows G axes d order position copies)
  refine ⟨fun i => (ids.1 (order i)).trans ?_,ids.2⟩
  exact congrArg Fin.val (order.symm_apply_apply i)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGroupedPortFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule PackedHistoryCircuit.Normalized.EnrichedOuter
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {np w D : ℕ} {σ : Type*} [Fintype σ] (p : Ports np)

variable {P : Type} {bits : P → ℕ} (N : Network D P bits) {V : ℕ}
    (sites : N.Site ↪ Fin V) (id : P ↪ Fin np) (reads : p.Reads N sites id)
    (vf : V ≤ 2^w) (wf : ∀ i, p.width i < 2^w) (x : σ → Bool)

/-- Every base row is occupied by its own tile argument. -/
theorem grouped_widths (tiles extent : ℕ) (fit : extent < 2^w) :
    (PortTable.mk tiles (Function.Embedding.refl _) (grouped tiles extent)).Widths (fun _ => extent) w :=
  ⟨fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim,fun _ => fit⟩

variable {m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : PackedHistoryCircuit.Normalized.SiteSchedule e)
    {n r d copies T headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
local notation "axes" => Fintype.card (Cube D)
local notation "tileN" => GridHosts.tileCount axes d
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "word" => 60*TeamScales.logWidth r n

include plan in
/-- The accepted seed plan pays the actual grouped argument width. -/
theorem seed_widths :
    (PortTable.mk tileN (Function.Embedding.refl _) (grouped tileN extent)).Widths (fun _ => extent) word :=
  grouped_widths tileN extent ((Nat.mul_le_mul_left copies (DeckGrid.seed_capacity_le n r axes d).1).trans_lt plan.small)

open TeamContraction EnrichedOuter.Boundary

variable {R time pins link inner : ℕ} {Edge : Type} (G : Wiring R r time pins link inner n Edge)

/-- The real physical seed uses its own tile ordinal for every grouped
attachment, for every installed private table and initializer assignment. -/
theorem seed_header_reads
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : (DeckGrid.seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Boundary.Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool) :
    let a := seedState S G d order position copies table words
    (grouped tileN extent).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  exact ⟨fun z => ((seedState_rows S G d order position copies table words).1 z).symm,
    fun _ => rfl,fun i hi => (hi ⟨i,rfl⟩).elim⟩

end Packing.Inherited.WorkWords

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
local notation "size₀" => seedSiteCapacity n r axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "data₀" => AddressCircuit.ProductSlots axes (depth S (d+1) 0+1)
local notation "header" => WorkWords.grouped tiles extent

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

/-- The actual one-copy stride and incidence area are both paid by the seed's box capacity. -/
theorem seedBirthPrograms_fit (words : O → Bool) (room : copies*(2*cap) < 2^w) (v : Fin axes → Deck (d+2)) :
    ((seedBirthPrograms S order position W tag sites edges ports table words v).program).size < 2^w := by
  let N := W.seedGrouped position
  let stride := BottomReports.bottomStride (3*size₀+incoming N v) size₀
  have cap₀ : stride ≤ cap := (Nat.le_add_left _ _).trans (W.seedBorn_room position v)
  have hi : incoming N v ≤ stride := by unfold stride BottomReports.bottomStride; omega
  change copies*stride + incoming (BottomRepeat.wide N copies) v < _
  rw [incoming_wide,← Nat.mul_add]
  exact (Nat.mul_le_mul_left copies (show stride + incoming N v ≤ 2*cap by omega)).trans_lt room

/-- Starting at a ready geometric seed, the augmented frame reads its real routed birth
programs and the grouped exterior header simultaneously, on every private input. -/
theorem seedWidthFrame_reads (x : σ → Bool) (budget : ℕ → ℕ)
    (good : Good (S := S) (start := d+1) (shape := B) («w» := w) (bits := fun _ : Fin tiles => extent) budget 0
      (seedState S G d order position copies table (base.eval x)))
    (room : copies*(2*cap) < 2^w) :
    let a := seedState S G d order position copies table (base.eval x)
    WidthReads (S := S) (start := d+1) (shape := B) («w» := w) (t := 0) (bits := fun _ : Fin tiles => extent) a
      (seedBirthPrograms S order position W tag sites edges ports table (base.eval x))
        ((seedWidthFrame S plan base).eval x) ∧
      (header).Reads a.pack.layout a.rows.site (Function.Embedding.refl _) := by
  intro a
  let N := W.seedGrouped position
  let boxes := fun v => W.seedStored position tag sites edges ports channels groups v
  have hp := seed_header_reads (d := d) (copies := copies) S G order position table (base.eval x)
  have wf := (seed_widths S plan).fit
  have full (j : Fin (B 0).sites) : j ∈ Set.range a.rows.site := by
    let u := Fin.cast (congrArg Shape.sites (gridShape_zero S d)) j
    exact ⟨a.pack.layout.attach u, Fin.ext ((seedState_rows S G d order position copies table (base.eval x)).1 u)⟩
  have geo := BottomPrep.frame_geometry (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.endPin (n := n) (r := r) (d := d) S) header (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀ x
  refine ⟨⟨geo,fun b => ?_⟩,hp⟩
  let stride (v : N.Site) := BottomReports.bottomStride (3*size₀+incoming N v) size₀
  let amount (v : N.Site) := if b then copies*stride v+incoming (BottomRepeat.wide N copies) v else copies*stride v
  have fitted (v : N.Site) : copies*stride v + incoming (BottomRepeat.wide N copies) v < 2^w :=
    seedBirthPrograms_fit S order position W tag sites edges ports table (base.eval x) room v
  have h := BottomPrep.frame_covers (Geo := O) (Data := data₀) (V := (B 0).sites) (E := (B 0).edges)
    («w» := w) (n := tiles) base (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.endPin (n := n) (r := r) (d := d) S) header (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.seedFit S plan)
    (fun _ => true) copies (3*size₀) size₀
    N a.rows.site a.rows.edge a.dummy (Function.Embedding.refl _) boxes x good.ready.names hp wf
    (fun j => iff_of_true rfl (full j))
    fitted b
  change Covers a.rows.site amount (assignedColumn b) ((seedWidthFrame S plan base).eval x) at h ⊢
  exact h

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n

local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "rs₀" => FrozenTape.Seed.rows n r order position channels groups copies
local notation3 (prettyPrint := false) "key₀" => order.symm.toEmbedding.trans (Fin.castLEEmb plan.fits)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*logWidth r n) 0))
local notation3 (prettyPrint := false) "fmt" => seedFormat G order position copies

variable [Fintype Edge] {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)

/-- On one and the same true initial state, the two work-width columns and
the entire opaque-box reference directory are exactly the installed private
programs' widths and chronological records. -/
theorem seedTapeFrame_reads (x : σ → Bool) (budget : ℕ → ℕ)
    (good : Good budget 0 (seedState S G d order position copies table (base.eval x)))
    (room : copies*(2*cap) < 2^w) (scalar : FrozenTape.Seed.scalarCap n r axes d copies < 2^w) :
    let a := seedState S G d order position copies table (base.eval x)
    let programs := seedBirthPrograms S order position W tag sites edges ports table (base.eval x)
    let publicBits := (seedTapeFrame S plan G order position base).eval x
    WidthReads a programs (publicBits ∘ Sum.inl) ∧
      (fmt).schema.Image (publicBits ∘ Sum.inr) (a.rows.site.trans Fin.valEmbedding)
        (fun v => (programs v).program) := by
  intro a programs publicBits
  have reads := seedWidthFrame_reads S plan base order position W tag sites edges ports table x budget good room
  have geom : publicBits ∘ Sum.inl = (seedWidthFrame S plan base).eval x := by
    funext j
    exact parallelFrame_eval_inl ..
  have tape : publicBits ∘ Sum.inr = (Bottom.frame rs₀ 0 w key₀).eval x := by
    funext j
    exact parallelFrame_eval_inr ..
  refine ⟨(congrArg (WidthReads a programs) geom).mpr reads.1,?_⟩
  have ids : a.rows.site.trans Fin.valEmbedding = (key₀).trans Fin.valEmbedding := by
    apply DFunLike.ext
    intro v
    have idAt := (seedState_rows S G d order position copies table (base.eval x)).1 (order.symm v)
    change (a.rows.site (order (order.symm v))).val = (order.symm v).val at idAt
    change (a.rows.site v).val = (order.symm v).val
    exact (congrArg (fun u => (a.rows.site u).val) (order.apply_symm_apply v)).symm.trans idAt
  have exactTape := W.seedBorn_frozen_image_at_width position tag sites edges ports channels groups copies key₀ 0 x scalar
  let sitesAt := fun v => (programs v).program
  exact (congrArg (fun z => (fmt).schema.Image z (a.rows.site.trans Fin.valEmbedding) sitesAt) tape).mpr
    ((congrArg (fun id => (fmt).schema.Image ((Bottom.frame rs₀ 0 w key₀).eval x) id sitesAt) ids).mpr exactTape)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBottomPrepPlan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open Shortening.PreparedBins TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar SelectedSchedule
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring teams r time pins link inner n Edge}

local notation "axes" => Fintype.card (Cube D)

local notation "w" => 60*TeamScales.logWidth r n

local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*TeamScales.logWidth r n) (BottomGridBank.bodyBudget cap)

variable {σ : Type} [Fintype σ] (base : Frame σ (Pins S (d+1) (OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0))

omit [NeZero D] in
/-- The actual total record budget for the seed pays both its work and incidence slab. -/
theorem seedBirth_room_of_mass (room : mass < 2^w) : copies*(2*cap) < 2^w := by
  apply lt_of_le_of_lt _ room
  change copies*(2*cap) ≤ baseMass _ cap _ copies dB
  unfold baseMass
  exact (Nat.mul_le_mul_left copies (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))).trans
    (Nat.le_add_left _ _)

variable (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSeedExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ]

local notation "axes" => Fintype.card (Cube D)
local notation "w" => 60*logWidth r n

local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "dB" => seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "geometric" => (plan.execute G order position σ).choose

omit [NeZero D] in
/-- Every scalar printed in the literal seed rows fits the same initial mass
used by the actual execution, including copies when a work range is empty. -/
theorem seedScalar_le_mass :
    FrozenTape.Seed.scalarCap n r axes d copies ≤ mass := by
  have body : 0 < BottomGridBank.bodyBudget cap := by unfold BottomGridBank.bodyBudget; positivity
  have desc : 0 < dB := by unfold seedDescriptionWidth; omega
  let H := seedChannelWidth n r axes d
  let degree := Fintype.card (Direction axes)
  have one : 1 ≤ 2*cap+dB+(2*degree+1)*H := by omega
  have b := Nat.mul_le_mul_left copies one
  rw [Nat.mul_one] at b
  have twos := Nat.mul_le_mul_left copies (show 2*cap ≤ 2*cap+dB+(2*degree+1)*H by omega)
  unfold FrozenTape.Seed.scalarCap initialMass baseMass
  change max 2 (max copies (max cap (2*copies*cap))) ≤
    seedPublicBase degree+12+810487*cap+copies*(2*cap+dB+(2*degree+1)*H)
  rw [show 2*copies*cap = copies*(2*cap) by ring]
  omega

/-- Simultaneous readback for every private verifier on this single public
leaf. The seed budget already pays for every scalar and every work bit. -/
theorem frozenStart_reads (room : mass < 2^w) {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state) (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (x : σ → Bool) :
    let a := Boundary.seedState S G d order position copies table ((geometric).eval x)
    let programs := Boundary.seedBirthPrograms S order position W tag sites edges ports table ((geometric).eval x)
    let words := (plan.frozenStart G order position σ).eval x
    Boundary.Good (boundaryBudget S mass) 0 a ∧ Boundary.WidthReads a programs (words ∘ Sum.inl) ∧
      (fmt).schema.Image (words ∘ Sum.inr) (a.rows.site.trans Fin.valEmbedding) (fun v => (programs v).program) := by
  intro a programs words
  obtain ⟨good,_⟩ := (plan.execute G order position σ).choose_spec.2.2 W tag sites edges ports table x
  refine ⟨good,?_⟩
  exact Boundary.seedTapeFrame_reads S plan G order position geometric W tag sites edges ports table x
    (boundaryBudget S mass) good (Boundary.seedBirth_room_of_mass room) ((seedScalar_le_mass (D:=D)).trans_lt room)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozenStart_reads := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan.frozenStart_reads

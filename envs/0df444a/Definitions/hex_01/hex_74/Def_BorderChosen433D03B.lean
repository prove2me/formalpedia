-- Prove2me | Definitions.hex_01.hex_74.Def_BorderChosen433D03B
-- name    : BorderChosen433D03B
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:51:16.911198+00:00
-- url     : https://prove2.me/theorems/017485ae-77df-53b9-9d3f-d9cbe562037a
-- title:
--   Frozen packet fields, program schemas and preparation costs
-- statement:
--   These definitions specify the fields and order of the frozen birth, subdivision, hook and terminal records. They assemble the layer tape from those records and record the capacities, local populations and processor results needed to execute a step. These definitions describe the tape at a frozen node, its input and output formats and the selected program schemas. They record the bounds for preparing an inherited round, the bottom round and fresh data, together with the layout and cost of carrying named fields. Adapted from OpenAI’s Lean proofs under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedFrozenSelectedSchemas.lean

import Mathlib
import Definitions.hex_d3.hex_ff.Def_BorderChosen433D03A
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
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
-- OAI.Computability.BorderVNP.PackedFrozenBirthFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open BankPacket BankJoint Word CellSparse Shortening.StaticRows Crossing ParseBatchSort
open scoped Classical

theorem tape_split {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) :
    tape rs = .const rs.length :: ((rs.take r.val).flatMap RecordCode.words ++
      (rs[r].words ++ (rs.drop (r.val+1)).flatMap RecordCode.words)) := by
  have h := congrArg (List.flatMap RecordCode.words) (List.take_append_drop r.val rs).symm
  rw [List.flatMap_append,List.drop_eq_getElem_cons r.isLt,List.flatMap_cons] at h
  exact congrArg (List.cons (.const rs.length)) h

/-- Word index of the indicated scalar in the full length-prefixed main-packet tape. -/
def wordIndex {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    Fin (tape rs).length :=
  ⟨((rs.take r.val).flatMap RecordCode.words).length+i.val+1,by
    rw [tape_split rs r]
    simp only [List.length_cons,List.length_append]
    have := i.isLt
    omega⟩

/-- This finite index reads the indicated word of that record, with every prefix and tag included. -/
theorem wordIndex_read {I : Type*} (rs : List (RecordCode I)) (r : Fin rs.length) (i : Fin rs[r].words.length) :
    (tape rs)[wordIndex rs r i] = rs[r].words[i] := by
  apply Option.some.inj
  change some (tape rs)[(wordIndex rs r i).val] = some rs[r].words[i.val]
  rw [←List.getElem?_eq_getElem (wordIndex rs r i).isLt,←List.getElem?_eq_getElem i.isLt]
  change (tape rs)[((rs.take r.val).flatMap RecordCode.words).length+i.val+1]? = rs[r].words[i.val]?
  rw [tape_split rs r,List.getElem?_cons_succ,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left i.isLt]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    (S : Type*) [Fintype S]

/-- All record slots of the immutable main bank at each seed site. -/
noncomputable abbrev Row := Σ sv : S × TemplateSite e, Fin (rows e first sv.2).length

/-- The single stored record expression at its finite template row. -/
noncomputable def code (r : Row e first S) : RecordCode (Operands e r.1.2) := (rows e first r.1.2)[r.2]

/-- Enumeration of each site's main records in source order, within one complete seed rectangle. -/
noncomputable def rowList : List (Row e first S) :=
  (List.ofFn (Fintype.equivFin (S × TemplateSite e)).symm).flatMap
    (fun z => List.ofFn (fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)))

/-- Relocation roles are fixed by the actual immutable seed schema. -/
noncomputable def fieldTags (r : Row e first S) : List Kind := (markedCode (code e first S r)).map Prod.fst

omit [Fintype S] in
theorem columns (r : Row e first S) : (fieldTags e first S r).length = (code e first S r).words.length := by
  rw [← markedCode_words (code e first S r),List.length_map,fieldTags,List.length_map]

/-- Select exactly the emitted binary scalar of this immutable record. -/
noncomputable def scalar (r : Row e first S) (i : Fin (fieldTags e first S r).length) : Output e first :=
  ⟨r.1.2,wordIndex (rows e first r.1.2) r.2 (Fin.cast (columns e first S r) i)⟩

/-- The frozen record is stored at the exact original compiler word indices. -/
noncomputable def schema (w : ℕ) : Schema (Row e first S) (S × Output e first × Fin w) where
  rows := rowList e first S
  tags := fieldTags e first S
  width _ := w
  pin r i b := (r.1.1,scalar e first S r i,b)

/-- Every scalar selected from the public word frame has its correct fixed relocation role. -/
theorem read {w d : ℕ} (x : Pins (Row e first S) (S × Output e first × Fin w) d → Bool)
    (raw : S → Raw e → ℕ) (h : ∀ a z, value (fun j => x (.inr (a,z,j))) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)
    (r : Row e first S) :
    (schema e first S w).read x r =
      marked ((code e first S r).read (fun i => word e (raw r.1.1) (pin e r.1.2 i))) := by
  let vals := fun i => word e (raw r.1.1) (pin e r.1.2 i)
  let c := code e first S r
  let codes := markedCode c
  rw [← markedCode_eval]
  unfold Schema.read
  apply List.ext_getElem
  · simp [schema,fieldTags]
  · intro i hi hj
    let j : Fin (fieldTags e first S r).length := ⟨i,by simpa [schema] using hi⟩
    let k := Fin.cast (columns e first S r) j
    let z := scalar e first S r j
    have hh := (h r.1.1 z).trans (expr_packet e first (raw r.1.1) z).symm
    have hc : expr e first z = c.words[k] := wordIndex_read _ _ _
    have hw : c.words[k] = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2 := by
      have hmap := markedCode_words c
      simpa [codes,k,j] using (List.getElem_of_eq hmap.symm (i := i) (by exact k.isLt))
    have hs : value (fun b => x (.inr (r.1.1,z,b))) = (codes[i]'(by simpa only [List.length_map,codes,c] using hj)).2.eval vals :=
      hh.trans (congrArg (WidthExpr.eval vals) (hc.trans hw))
    rw [List.getElem_ofFn,List.getElem_map]
    apply Prod.ext
    · simp [schema,fieldTags]
    · exact hs

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- One possible terminal hook per old cable, direction, and source/destination end. -/
abbrev Row (old D : ℕ) := Fin old × Fin D × Bool

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- The actual reserved successor edge row at the selected end of a matched band. -/
def candidate (r : Row old D) : Fin (edgeCapacity e old n) :=
  bandCandidate e n (if r.2.2 then 0 else 1) r.1 (some (r.2.1,true))

/-- Public destination-site key of an inserted terminal. -/
noncomputable def terminalIndex : S × (Fin D × Bool) ↪ Fin (2^d) where
  toFun t := F.sites (siteSlot e sites (seed t.1) (.inr (.inl t.2)))
  inj' := by
    rintro ⟨a,u⟩ ⟨b,v⟩ eqn
    have h := F.sites.injective eqn
    have h' := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective h))
    exact Prod.ext (seed.injective (congrArg Prod.fst h'))
      (Sum.inl.inj (Sum.inr.inj ((Fintype.equivFin (TemplateSite e)).injective (congrArg Prod.snd h'))))

abbrev Input := σ ⊕ (S × Option (Fin e.count) × Fin w)

def table (t : S × (Fin D × Bool)) (j : Fin w) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inr (t.1,none,j))

def query (r : Row old D) (j : Fin d) : Expr (Input (σ := σ) (S := S) e (w := w)) :=
  .input (.inl (F.ptr (.inl (.inr (candidate e (n := n) r))) j))

/-- A single fixed weighted lookup network serves the entire array of hook candidates. -/
noncomputable def matched : Frame σ (Row old D × Fin w) :=
  (PackedLookup.lookup (PackedHistogram.layout (S × (Fin D × Bool)) (Row old D))
    (terminalIndex e seed F) (table (σ := σ) (S := S) e) (query (S := S) e F)).subst counts.withInput

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C304 := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C304 e p bin perm positive first q).Site → Fin C) (aux : (G_C304 e p bin perm positive first q).Site → ℕ)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit PackedHistoryCircuit.RouteRows

/-- Old cable rows interleave the two endpoint candidates; exterior ports follow. -/
abbrev Old (m np : ℕ) := (Fin m × Bool) ⊕ Fin np

/-- The old endpoint candidates followed by the fixed interior relay rectangle. -/
abbrev Row (m np extra : ℕ) := Old m np ⊕ (Fin m × Fin extra)

/-- Old physical end selected by a raw candidate. -/
def oldEnd {m np : ℕ} : Old m np → End m np
  | .inl (e,side) => Layer.edgeEnd e side
  | .inr p => .inr p

/-- Stripe ID of an individual new hop, before checking row occupancy. -/
def hop {m extra : ℕ} (e : Fin m) (j : Fin (extra+1)) : Fin ((extra+1)*m) := edgeIndex m extra (e,j)

/-- Endpoint of the first or last reserved hop. The public last-hop flag selects
the long route, or hop zero for a cable with no inserted relay. -/
def oldTarget {m np extra : ℕ} (r : Old m np) (long : Bool) : End ((extra+1)*m) np :=
  match r with
  | .inr p => .inr p
  | .inl (e,side) => Layer.edgeEnd (hop e (if side then 0 else if long then Fin.last extra else 0)) side

/-- The predecessor word ends at the relay. -/
def relayLeft {m np extra : ℕ} (e : Fin m) (j : Fin extra) : End ((extra+1)*m) np :=
  Layer.edgeEnd (hop e j.castSucc) false

/-- The successor word starts at the same relay. -/
def relayRight {m np extra : ℕ} (e : Fin m) (j : Fin extra) : End ((extra+1)*m) np :=
  Layer.edgeEnd (hop e j.succ) true

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenRowCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening Shortening.StaticRows Shortening.PublicCapacity Crossing BankJoint
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The two sparse geometry dimensions whose occupied/empty bands both persist. -/
def physicalRows (s : Shape) := s.sites+s.edges

/-- Actual fixed main birth rows at one seed, including paid sites and terminals. -/
noncomputable def mainRows (first : Fin D × Bool) :=
  ∑ v : TemplateSite e, (rows e first v).length

/-- The complete fresh combining record rectangle attached at this node. -/
noncomputable abbrev RoundRows (first : Fin D × Bool) (A : Type*) (old np : ℕ) :=
  Layer.Row old D np ⊕ (Birth.Row e first A ⊕ InheritedHook.Row old D)

/-- The actual payload pin rectangle, with immutable bit widths at the producing node. -/
noncomputable abbrev RoundData (first : Fin D × Bool) (A : Type*) (old np w : ℕ) :=
  (Layer.Row old D np × Fin 9 × Fin w) ⊕ ((A × Output e first × Fin w) ⊕ (InheritedHook.Row old D × Fin 9 × Fin w))

/-- Fixed multiplier for the physical row and scalar counts of a combining node. -/
noncomputable def roundSlots (first : Fin D × Bool) := 9*(6*D+3)+mainRows e first+Fintype.card (Output e first)+1

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBirthOwner
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening.StaticRows Crossing ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork BankJoint
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w))

/-- Integer owner in the physical rectangular site directory. -/
noncomputable def slot (z : S × TemplateSite e) : Fin (siteCapacity e old n) := siteSlot e old (seed z.1) z.2

/-- The fixed owner key and its shared always-live flag. -/
noncomputable def literal (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm ⟨(slot e seed old r.1).val % 2^d,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ b

/-- Compiled immutable owner words and the original public packet bits. -/
noncomputable def frame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (literal e first seed old r.1 r.2)
  parallelFrame keys packet

/-- Every represented main row is enabled, including repeated zero-copy boxes. -/
theorem active (x : σ → Bool) (r : Row e first S) :
    (frame (d := d) e first seed old packet).eval x (.inl (r,.inl ())) = true := by
  simp [frame,literal,StatementCircuit.Expr.eval]

/-- The owner circuit names the exact public site, with no truncation at the chosen key width. -/
theorem owner_value (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool) (r : Row e first S) :
    owner ((frame (d := d) e first seed old packet).eval x) r = (slot e seed old r.1).val := by
  have h := (slot e seed old r.1).isLt.trans_le fit
  simp [owner,frame,literal,StatementCircuit.Expr.eval,Nat.mod_eq_of_lt h]
  exact value_encode ⟨(slot e seed old r.1).val,h⟩

/-- The public packet's scalar bits are forwarded directly to the immutable tape. -/
theorem payload (x : σ → Bool) (z : S × Output e first × Fin w) :
    (frame (d := d) e first seed old packet).eval x (.inr z) = packet.eval x z :=
  parallelFrame_eval_inr ..

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open scoped Classical

/-- The four live numeric operands of one hook equality. -/
inductive Arg where | matched | span | ordinal | wire
  deriving DecidableEq

instance : Fintype Arg := ⟨{.matched,.span,.ordinal,.wire},by intro i; cases i <;> simp⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The terminal original row's start per matched block. -/
noncomputable def originalScale := (Fintype.equivFin (Unit ⊕ Unit ⊕ Fin e.count) (.inr (.inl ()))).val *
  (Nat.clog 2 e.count+2*m)

/-- The generated record word tape for one candidate, with exact copy and lane strides. -/
noncomputable def code : RecordCode Arg :=
  let stage := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched (originalScale e)) (.field .ordinal)
  let work := Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)
  let cable := WidthExpr.binary .add (PoolCircuit.scaleExpr .matched work) (.field .wire)
  .equal (.const 1) (.field .span) ⟨stage,.const 0,.const 1⟩ ⟨cable,.const 0,.const 1⟩

/-- The compressed tag, copy and span fields and the two three-word ports occupy nine words. -/
theorem code_length : (code e).words.length = 9 := rfl

/-- Fixed straight-line node count for the nine payload fields. -/
noncomputable def nodes := ∑ j : Fin 9, ((code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)).nodes

/-- The mathematical four-field row for a clipped hook whose physical destination owns the terminal. -/
def fields (j span ordinal wire : ℕ) : Arg → ℕ
  | .matched => j | .span => span | .ordinal => ordinal | .wire => wire

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C305 := (output e p bin perm positive first q).layout
variable (a : S) {ns ne np : ℕ} (siteID : (G_C305 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C305 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (binName : S → ℕ) (d : Fin D) (z : {z : p.layout.Edge // bin z = some (perm d a)}) (src : Bool)





end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- Shared numeric input vector of every potential clipped-hook packet. -/
noncomputable def operands : Frame σ (Row old D × Arg × Fin w) :=
  let joined := parallelFrame (matched e seed F counts) (parallelFrame cut (Views.frame F))
  joined.select fun (t : Row old D × Arg × Fin w) =>
    let r := t.1
    let j := t.2.2
    let b : Band D := some (r.2.1,true)
    match t.2.1 with
    | .matched => .inl (r,j)
    | .span => .inr (.inl ((r.1,b),.span,j))
    | .ordinal => .inr (.inl ((r.1,b),.ordinal,j))
    | .wire => .inr (.inr (.inl (.inl (.inr (candidate e (n := n) r))),j))

/-- One scalar expression in the nine-word native payload. -/
noncomputable def wordExpr (j : Fin 9) : WidthExpr Arg :=
  (code e).words[j.val]'(j.isLt.trans_eq (code_length e).symm)

omit [NeZero D] in
/-- Reading the nine expression values produces the native serialized equality in order. -/
theorem wordExpr_value (x : Arg → ℕ) (j : Fin 9) :
    (wordExpr e j).eval x = (Packet.record ((code e).read x))[j.val]?.getD 0 := by
  rw [← RecordCode.words_eval]
  simp [wordExpr,j.isLt.trans_eq (code_length e).symm]

/-- The enable bit, destination site pointer, and nine words of one live hook packet. -/
abbrev Column (d w : ℕ) := Unit ⊕ (Fin d ⊕ (Fin 9 × Fin w))

variable (occupied : Fin (edgeCapacity e old n) → σ)

omit [NeZero D] in
/-- Emit all hook packets for all live branches using one gate list chosen only
from the static input pins. Disabled candidates retain an explicit zero enable. -/
theorem exists_frame :
    ∃ f : Frame σ (Row old D × Column d w), f.size ≤ (operands e seed F counts cut).size+1+
      Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) ∧
    ∀ x r, f.eval x (r,.inl ()) = x (occupied (candidate e (n := n) r)) ∧
      (∀ j, f.eval x (r,.inr (.inl j)) = x (F.ptr (.inl (.inr (candidate e (n := n) r))) j)) ∧
      ∀ j : Fin 9, let input := fun i => value (fun l => (operands e seed F counts cut).eval x (r,i,l))
        (wordExpr e j).Fits w input →
          value (fun l => f.eval x (r,.inr (.inr (j,l)))) = (Packet.record ((code e).read input))[j.val]?.getD 0 := by
  let source := operands e seed F counts cut
  let leaf (t : Row old D × Fin 9) := ((wordExpr e t.2).frame w).subst
    (Frame.initial (fun i : Arg × Fin w => (t.1,i)))
  obtain ⟨joint,hs,he⟩ := exists_parallelFrames leaf
  let payload := joint.subst source
  let flags : Frame σ (Row old D × (Unit ⊕ Fin d)) := Frame.initial fun t => t.2.elim
    (fun _ => occupied (candidate e (n := n) t.1)) (fun j => F.ptr (.inl (.inr (candidate e (n := n) t.1))) j)
  let pins (t : Row old D × Column d w) : (Row old D × (Unit ⊕ Fin d)) ⊕ (Σ _ : Row old D × Fin 9, Fin w) :=
    match t.2 with
    | .inl u => .inl (t.1,.inl u)
    | .inr (.inl j) => .inl (t.1,.inr j)
    | .inr (.inr (k,j)) => .inr ⟨(t.1,k),j⟩
  let out := (parallelFrame flags payload).select pins
  refine ⟨out,?_,fun x r => ⟨?_,?_,?_⟩⟩
  · have hl (t : Row old D × Fin 9) : (leaf t).size ≤ (wordExpr e t.2).nodes*(100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (wordExpr e t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => hl t
    have hn : (∑ t : Row old D × Fin 9,(wordExpr e t.2).nodes*(100*(w+1)^2)) =
        Fintype.card (Row old D)*(nodes e*(100*(w+1)^2)) := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Row old D, ∑ j : Fin 9,(wordExpr e j).nodes*(100*(w+1)^2)) = _
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.sum_mul]
      rfl
    rw [hn] at hsum
    simp only [out,Frame.select_size,parallelFrame_size,flags,Frame.initial_size,payload,Frame.subst_size,zero_add,source]
    omega
  · simp [out,pins,flags]
  · intro j
    simp [out,pins,flags]
  · intro j input hfit
    let localBits := fun i : Arg × Fin w => source.eval x (r,i)
    have hv : (fun l => out.eval x (r,.inr (.inr (j,l)))) = ((wordExpr e j).frame w).eval localBits := by
      funext l
      simp [out,pins,payload,he,leaf,localBits]
      congr 1
      funext i
      simp
    rw [hv]
    exact ((wordExpr e j).frame_value w localBits hfit).trans (wordExpr_value e input j)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateSource
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Physical widths, endpoint pointers, live flags and retained work-prefix lookups. -/
structure Fields (m np extra d d' w : ℕ) (σ : Type*) where
  /-- Cable widths, with zero in every unoccupied slot. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Exterior widths, with zero in every unoccupied slot. -/
  portWidth : Fin np → Fin w → σ
  /-- Old endpoint owners, used to suppress the second record of a loop. -/
  oldPtr : End m np → Fin d → σ
  /-- Successor endpoint owners in the new site directory. -/
  newPtr : End ((extra+1)*m) np → Fin d' → σ
  /-- Actual old incidence starts, including the loop prefix. -/
  oldView : End m np → Fin w → σ
  /-- Actual new incidence starts. -/
  newView : End ((extra+1)*m) np → Fin w → σ
  /-- Live successor cable rows, including zero-width cables. -/
  present : Fin ((extra+1)*m) → σ
  /-- Work prefix returned by batched lookup on the old endpoint's site. -/
  work : End m np → Fin w → σ
  /-- Full old site extent returned by the same lookup. -/
  extent : End m np → Fin w → σ

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

/-- Width wires of the old argument supplied by one retained candidate. -/
def widthPins : Old m np → Fin w → σ := Sum.elim (F.edgeWidth ∘ Prod.fst) F.portWidth

def positive (r : Old m np) : Expr σ :=
  .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (fun j => .input (widthPins F r j)) (fun _ => .const false))

def distinct (i : Fin m) : Expr σ := .not (OAI.Computability.BorderVNP.ParseRecords.eqWord
  (fun j => .input (F.oldPtr (Layer.edgeEnd i true) j))
  (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)))

def enable : Row m np extra → Expr σ
  | .inl (.inl (i,false)) => .and (positive F (.inl (i,false))) (distinct F i)
  | .inl r => positive F r
  | .inr (e,j) => .input (F.present (hop e j.succ))

/-- The old cable's actual last reserved hop exists on a long route. -/
def long (x : σ → Bool) : Old m np → Bool
  | .inl (i,_) => x (F.present (hop i (Fin.last extra)))
  | .inr _ => false

def fetch {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) : Expr σ :=
  match r with
  | .inl (i,false) => mux (.input (F.present (hop i (Fin.last extra))))
      (.input (pins (oldTarget (.inl (i,false)) true) j)) (.input (pins (oldTarget (.inl (i,false)) false) j))
  | _ => .input (pins (oldTarget r false) j)

omit [Fintype σ] in
theorem fetch_eval {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) (x : σ → Bool) :
    (fetch F pins r j).eval x = x (pins (oldTarget r (long F x r)) j) := by
  rcases r with ⟨i,side⟩ | p
  · cases side <;> cases h : x (F.present (hop i (Fin.last extra))) <;>
      simp [fetch,long,oldTarget,mux_eval,StatementCircuit.Expr.eval,h]
  · rfl

def args (row : Row m np extra) (j : Fin w) : Layer.Arg → Expr σ :=
  match row with
  | .inl r => fun
    | .work => .input (F.work (oldEnd r) j)
    | .extent => .input (F.extent (oldEnd r) j)
    | .clip => .const false
    | .oldBase => .input (F.oldView (oldEnd r) j)
    | .newBase => fetch F F.newView r j
    | .width => .input (widthPins F r j)
  | .inr (e,k) => fun
    | .work | .extent | .clip => .const false
    | .oldBase => .input (F.newView (relayLeft e k) j)
    | .newBase => .input (F.newView (relayRight e k) j)
    | .width => .input (F.edgeWidth e j)

def expr : Row m np extra × Layer.Column d' w → Expr σ
  | (r,.inl ()) => enable F r
  | (.inl r,.inr (.inl j)) => fetch F F.newPtr r j
  | (.inr (e,k),.inr (.inl j)) => .input (F.newPtr (relayLeft e k) j)
  | (r,.inr (.inr (a,j))) => args F r j a

/-- One sparse endpoint/relay operand row for each public rectangle position. -/
noncomputable def source : Frame σ (Row m np extra × Layer.Column d' w) := (Frame.initial id).step (expr F)

/-- The scalar operands of the actual equality command. Relays have zero work
and both words are already in their one-copy physical incidence array. -/
def values (x : σ → Bool) : Row m np extra → Layer.Arg → ℕ
  | .inl r,.work => value (x ∘ F.work (oldEnd r))
  | .inl r,.extent => value (x ∘ F.extent (oldEnd r))
  | .inl r,.oldBase => value (x ∘ F.oldView (oldEnd r))
  | .inl r,.newBase => value (x ∘ F.newView (oldTarget r (long F x r)))
  | .inl r,.width => value (x ∘ widthPins F r)
  | .inr (e,j),.oldBase => value (x ∘ F.newView (relayLeft e j))
  | .inr (e,j),.newBase => value (x ∘ F.newView (relayRight e j))
  | .inr (e,_),.width => value (x ∘ F.edgeWidth e)
  | _,_ => 0

/-- Every output operand bit belongs to its selected field, including the dynamic last hop. -/
theorem source_value (r : Row m np extra) (a : Layer.Arg) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inr (a,j)))) = values F x r a := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with r | ⟨e,k⟩ <;> cases a <;>
    simp [source,expr,ini,args,values,fetch_eval,StatementCircuit.Expr.eval,Function.comp_def,OAI.Computability.BorderVNP.Packing.CellAddressCircuit.zero_value]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s m np extra C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (old : CellAddressCircuit.Fields s m np C d k w σ)
variable (new : CellAddressCircuit.Fields (s+extra*m) ((extra+1)*m) np C' d' k' w σ)
variable (work extent : Fin s → Fin w → σ) (present : Fin ((extra+1)*m) → σ)

/-- All inputs and shared scan/lookup outputs, retained once for the complete rectangle. -/
abbrev Table (σ : Type*) (s m np extra w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s m np s × Fin w) ⊕
    ((CellAddressViews.View (s+extra*m) ((extra+1)*m) np (s+extra*m) × Fin w) ⊕
      ((End m np × Fin w) ⊕ (End m np × Fin w))))

/-- Share both virtual singleton-cell incidence scans and the two work prefix lookups. -/
noncomputable def table : Frame σ (Table σ s m np extra w) :=
  (parallelFrame (Views.frame old) (parallelFrame (Views.frame new)
    (parallelFrame (Layer.prefixFrame old work) (Layer.prefixFrame old extent)))).withInput

/-- Input pins, output lanes of the old and new address scans, and work fields read at old ends. -/
def tableFields : Fields m np extra d d' w (Table σ s m np extra w) where
  edgeWidth i j := .inl (old.edgeWidth i j)
  portWidth i j := .inl (old.portWidth i j)
  oldPtr e j := .inl (old.ptr e j)
  newPtr e j := .inl (new.ptr e j)
  oldView e j := .inr (.inl (.inl e,j))
  newView e j := .inr (.inr (.inl (.inl e,j)))
  present i := .inl (present i)
  work e j := .inr (.inr (.inr (.inl (e,j))))
  extent e j := .inr (.inr (.inr (.inr (e,j))))

/-- Actual shared operand circuit on the raw public geometry words. -/
noncomputable def inputs : Frame σ (Row m np extra × Layer.Column d' w) :=
  (source (tableFields old new present)).subst (table old new work extent)

/-- The returned equality rows contain all nine serialized words with their relocation
tags, their active bits, and the live endpoint's owner in the successor site directory. -/
theorem emit_subdivision :
    ∃ f : Frame σ (Row m np extra × (Unit ⊕ (Fin d' ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs old new work extent present).size+1+Fintype.card (Row m np extra)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs old new work extent present).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs old new work extent present).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : Row m np extra),
        let arg := values (tableFields old new present) ((table old new work extent).eval x) r
        1 < 2^w → arg .work+(arg .oldBase+arg .clip)<2^w → arg .extent+arg .newBase<2^w →
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (Layer.command arg) := by
  obtain ⟨f,hf,ha,ho,hw⟩ := Layer.emit d' w (inputs old new work extent present)
  refine ⟨f,hf,ha,ho,?_⟩
  intro x r arg h1 hl hr
  have he : (fun a => value (fun j => (inputs old new work extent present).eval x (r,.inr (.inr (a,j))))) = arg := by
    funext a
    simpa only [inputs,Frame.subst_eval] using source_value (tableFields old new present) r a
      ((table old new work extent).eval x)
  have fields := hw x r
  dsimp only at fields
  rw [he] at fields
  have v (a : Layer.Arg) : value (fun j => (inputs old new work extent present).eval x (r,.inr (.inr (a,j)))) = arg a := congrFun he a
  apply fields h1
  · simpa only [v] using hl
  · simpa only [v] using hr

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddressCircuit PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Endpoint candidates, with the exterior ports following both sides of each cable. -/
abbrev Row (m np : ℕ) := Subdivision.Gates.Old m np

/-- Shared virtual starts, physical starts, and looked-up private work widths. -/
abbrev Front (σ : Type*) (s m np C w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s m np s × Fin w) ⊕
    ((CellAddressViews.View s m np C × Fin w) ⊕ (End m np × Fin w)))

/-- The shared geometry and the physical site prefix selected by each endpoint. -/
abbrev Pins (σ : Type*) (s m np C w : ℕ) := Front σ s m np C w ⊕ (End m np × Fin w)

variable {s m np C d k w : ℕ} {σ : Type*} [Fintype σ]
    (F : Fields s m np C d k w σ) (work : Fin s → Fin w → σ)

/-- The two allocation scans and the endpoint lookup of the private work width. -/
noncomputable def front : Frame σ (Front σ s m np C w) :=
  (parallelFrame (Views.frame F) (parallelFrame (CellAddressViews.frame F) (Layer.prefixFrame F work))).withInput

/-- Read each endpoint's site prefix from the physical allocation scan. -/
noncomputable def sitePrefixes : Frame (Front σ s m np C w) (End m np × Fin w) :=
  PackedLookup.lookup (layout (Fin s) (End m np)) F.sites
    (fun v j => .input (.inr (.inr (.inl (.inr (.inl v),j))))) (fun u j => .input (.inl (F.ptr u j)))

/-- Raw and computed pins consumed by the row selector. -/
noncomputable def pins : Frame σ (Pins σ s m np C w) := (sitePrefixes F).withInput.subst (front F work)

variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

def ptr (u : End m np) (j : Fin d) : Expr (Pins σ s m np C w) := .input (.inl (.inl (F.ptr u j)))

def different (i : Fin m) : Expr (Pins σ s m np C w) :=
  .not (OAI.Computability.BorderVNP.ParseRecords.eqWord (ptr F (Layer.edgeEnd i true)) (ptr F (Layer.edgeEnd i false)))

def active : Row m np → Expr (Pins σ s m np C w)
  | .inl (i,true) => .input (.inl (.inl (occupied i)))
  | .inl (i,false) => .and (.input (.inl (.inl (occupied i)))) (different F i)
  | .inr p => .const (portUsed p)

/-- Source wires of the nine scalar field expressions. The cell prefix belongs
to the staged site side only. The canonical endpoint already has a cell address. -/
def operand (r : Row m np) (j : Fin w) : Layer.Arg → Expr (Pins σ s m np C w)
  | .work => .input (.inr (Subdivision.Gates.oldEnd r,j))
  | .oldBase => .input (.inl (.inr (.inr (.inr (Subdivision.Gates.oldEnd r,j)))))
  | .clip => .input (.inl (.inr (.inl (.inl (Subdivision.Gates.oldEnd r),j))))
  | .extent => .const false
  | .newBase => .input (.inl (.inr (.inr (.inl (.inl (Subdivision.Gates.oldEnd r),j)))))
  | .width => .input (.inl (.inl (r.elim (fun t => F.edgeWidth t.1 j) (fun p => F.portWidth p j))))

def select : Row m np × Layer.Column d w → Expr (Pins σ s m np C w)
  | (r,.inl ()) => active F occupied portUsed r
  | (r,.inr (.inl j)) => ptr F (Subdivision.Gates.oldEnd r) j
  | (r,.inr (.inr (a,j))) => operand F r j a

/-- Fixed final binding rows on the raw geometry, including actual live zero-width words. -/
noncomputable def inputs : Frame σ (Row m np × Layer.Column d w) :=
  (pins F work).step (select F occupied portUsed)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeSections
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B R' B' σ V : Type*} {d : ℕ} (S : Schema R B) (T : Schema R' B')

/-- A publicly addressed portion of a physical site's row list. Empty sections
are allowed; enabled records always name actual sites. -/
abbrev Schema.Section (x : Pins R B d → Bool) (id : V ↪ ℕ) (rows : V → List Record) : Prop :=
  S.Block x id fun v => (rows v).map marked

variable [Fintype R] [Fintype B] [Fintype R'] [Fintype B'] [Fintype σ]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenTapeRound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open BankJoint InheritedBank InheritedProfile
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type} [Fintype P] {bits : P → ℕ} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool)
variable (first : Fin D × Bool) (q : Counts e p bin perm) (binName : A → ℕ) (position : e.Entry → ℕ)
noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Main intrinsic row block of a newly inserted origin, terminal or paid site. -/
noncomputable def birthRows : SiteShape e p A → List Record :=
  Sum.elim (fun _ => []) (fun z => emitted e first (relativeRaw e p bin perm positive first q z.1 edgeID portID) z.2)



section Joint

variable {R₀ R₁ R₂ R₃ B₀ B₁ B₂ B₃ σ : Type*} [Fintype σ]
variable [Fintype R₀] [Fintype R₁] [Fintype R₂] [Fintype R₃]
variable [Fintype B₀] [Fintype B₁] [Fintype B₂] [Fintype B₃]
variable (S₀ : Schema R₀ B₀) (S₁ : Schema R₁ B₁) (S₂ : Schema R₂ B₂) (S₃ : Schema R₃ B₃)
variable {d : ℕ} (f₀ : Frame σ (Pins R₀ B₀ d)) (f₁ : Frame σ (Pins R₁ B₁ d))
variable (f₂ : Frame σ (Pins R₂ B₂ d)) (f₃ : Frame σ (Pins R₃ B₃ d))

/-- Fixed schema of the carried, newly clipped, seed-main and terminal-hook arrays. -/
def nodeSchema := S₀.append (S₁.append (S₂.append S₃))

/-- Join the four real emitters on their common source table. This frame is independent
of the geometric branch and retains both presence and complete scalar payloads. -/
noncomputable def nodeFrame := appendFrame f₀ (appendFrame f₁ (appendFrame f₂ f₃))

end Joint

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenLayerTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 (prettyPrint := false) "rows" => Layer.Row old D np
local notation3 (prettyPrint := false) "src" => Layer.inputs e oldF newF cut work extent occupied portUsed successor

/-- All reserved endpoint-band and port slots, in the public rectangle order. -/
noncomputable def rectangle (old D np : ℕ) : List (Layer.Row old D np) :=
  (List.finRange (Fintype.card (Layer.Row old D np))).map Layer.order.symm

/-- The immutable schema of the new tie block, before splicing in previous layers. -/
noncomputable def schema (old D np w : ℕ) := NineWords.schema (rectangle old D np) w

theorem active_owner {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (x : σ → Bool)
    (h : Views.EndpointData p.layout oldF siteID oldID portID x)
    (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
    (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID) (r : rows) (on : (src).eval x (r,.inl ()) = true) :
    ∃ v, value (fun j => (src).eval x (r,.inr (.inl j))) = (oldF.sites (siteID v)).val := by
  have ho : value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (Layer.endpoint r)) := by
    simp only [Layer.inputs,Frame.subst_eval,Layer.source_owner,Layer.tableFields,Layer.table,Frame.withInput_eval_inl,
      Function.comp_def]
  rw [ho]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_live,Layer.tableFields,Layer.table,Frame.withInput_eval_inl]
      at on
    obtain ⟨z,rfl⟩ := (used _).mp on.1
    cases side
    · exact ⟨p.layout.dst z,h.dst z⟩
    · exact ⟨p.layout.src z,h.src z⟩
  · simp only [Layer.inputs,Frame.subst_eval,Layer.source_port_live,Layer.tableFields] at on
    obtain ⟨a,rfl⟩ := (ports _).mp on
    exact ⟨p.layout.attach a,h.attach a⟩

variable [NeZero D]

/-- Contract of the physical interval emitter for all real geometric inputs. Every enabled row
has an attained owner. Its per-site records include all nine tagged scalars in source order. -/
def Realizes {z : ℕ} (code : Fin s ↪ Fin (2^z)) (f : Frame σ (Pins rows (rows × Fin 9 × Fin w) z)) : Prop :=
  ∀ {P : Type*} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
    (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ) (x : σ → Bool),
    Layer.RealInputs e oldF newF cut work extent successor p bin perm binName positive first q
      siteID oldID portID seed states prior payload x →
    (∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID) →
    (∀ i, portUsed i = true ↔ i ∈ Set.range portID) →
    (schema old D np w).Block (f.eval x) (fun v => (code (siteID v)).val)
      (fun v => (Layer.orderedCuts p oldID portID v e bin perm binName positive first q
        (outputRows e p bin perm positive first q oldID seed)).map (fun sl => marked (sl.record (states v))))

/-- Total gate bound for the two site tables, branch cut lookups and the nine scalar emitters. -/
noncomputable def budget := (Layer.table e oldF newF cut work extent).size +
    Fintype.card rows*(1+d+6*w)*(30*d+16) + 1 + Fintype.card rows*(4500*(w+1)^2)

/-- One fixed physical frame freezes all inherited commands under the old site keys. -/
theorem exists_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent ∧
      Realizes e oldF newF cut work extent occupied portUsed successor oldF.sites f := by
  obtain ⟨f,size,active,ownerBit,words⟩ := Layer.exists_frozen e oldF newF cut work extent occupied portUsed successor
  refine ⟨NineWords.adapt f,by simpa only [budget,NineWords.adapt_size] using size,?_⟩
  intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
  constructor
  · intro r _ en
    simp only [NineWords.adapt,Frame.select_eval,NineWords.pin,active] at en
    simpa only [owner,NineWords.adapt,Frame.select_eval,NineWords.pin,ownerBit] using
      active_owner e oldF newF cut work extent occupied portUsed successor p siteID oldID portID x
        h.previous used ports r en
  · intro v
    rw [schema,NineWords.atSite]
    have orderEq := Layer.selectedAt_names e oldF newF cut work extent occupied portUsed successor
      p siteID oldID portID h.previous used ports v
    simp only [rectangle,List.filter_map,Function.comp_def,active,ownerBit]
    simp only [Layer.selectedAt] at orderEq
    rw [orderEq,Layer.orderedCuts,List.map_ofFn,List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    exact words p bin perm binName positive first q siteID oldID portID seed states prior payload x h v
      (Layer.index p oldID portID v i)

/-- The successor's actual code on the prefix occupied by retained sites. -/
noncomputable def retainedCode : Fin s ↪ Fin (2^d') :=
  (Fin.castAddEmb (seeds * Fintype.card (TemplateSite e))).trans newF.sites

/-- One fixed frozen-tape frame names its nine-word records directly in the successor site
directory. The extra batch translates only owner keys and leaves the immutable fields in place. -/
theorem exists_successor_layer :
    ∃ f, f.size ≤ budget e oldF newF cut work extent + lookupCost s (Fintype.card rows) d d' ∧
      Realizes e oldF newF cut work extent occupied portUsed successor (retainedCode e newF) f := by
  obtain ⟨f,hf,real⟩ := exists_layer e oldF newF cut work extent occupied portUsed successor
  let next := retainedCode e newF
  refine ⟨(rekey oldF.sites next).subst f,?_,?_⟩
  · rw [Frame.subst_size]
    exact Nat.add_le_add hf (rekey_size _ _)
  · intro P _ bits A _ p bin perm binName positive first q siteID oldID portID seed states prior payload x h used ports
    have he : ((rekey oldF.sites next).subst f).eval x = (rekey oldF.sites next).eval (f.eval x) := by
      funext z; rw [Frame.subst_eval]
    rw [he]
    exact (real p bin perm binName positive first q siteID oldID portID seed states
      prior payload x h used ports).rekey _ oldF.sites next

end Packing.Inherited.FrozenTape.LayerRows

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

/-- An interval ordinal and a choice of the clamp or equality record. -/
abbrev Row (n : ℕ) := Fin n × Bool
/-- A bit in one of the nine record words reserved at an interval ordinal. -/
abbrev Payload (n w : ℕ) := Fin n × Fin 9 × Fin w

def count (sourced : Bool) := if sourced then 9 else 6

theorem count_le (b : Bool) : count b ≤ 9 := by cases b <;> decide

def tags (b : Bool) := List.ofFn fun k : Fin (count b) => Layer.kind (k.castLE (count_le b))

/-- The two fixed row shapes at each interval ordinal share their physical nine-word bank. -/
def schema (n w : ℕ) : Schema (Row n) (Payload n w) where
  rows := (List.finRange n).flatMap fun i => [(i,false),(i,true)]
  tags r := tags r.2
  width _ := w
  pin r i j := (r.1,⟨i.val,by have h : i.val < (tags r.2).length := i.isLt; simp only [tags,List.length_ofFn] at h; exact h.trans_le (count_le _)⟩,j)

variable {n w : ℕ}

end Packing.Inherited.FrozenTape.Sewn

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

/-- A current site program, its intrinsic program at birth and its installed interval history. -/
structure Site.Lineage (inc : ℕ) where
  /-- Intrinsic bottom, origin, terminal or paid program. -/
  birth : Site
  /-- Current executable private program. -/
  program : Site
  /-- True successive interval installs from birth to this state. -/
  retention : birth.Retention program
  /-- All physical incidence words have their actual current extent. -/
  size : program.incoming = inc

/-- Start at the site's intrinsic program with its independent private choices. -/
def Site.Lineage.start (s : Site) {inc : ℕ} (h : s.incoming = inc) : Site.Lineage inc := ⟨s,s,.refl s,h⟩

open Crossing

/-- Actual installed private programs at every host of a network. -/
noncomputable abbrev Site.Programs {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits) :=
  (v : N.Site) → Site.Lineage (Inherited.incoming N v)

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

noncomputable abbrev oldEdge := CutCircuit.denseRows (raw child).layout s.slot
noncomputable abbrev cuts (v : s.input.layout.Site) :=
  Layer.orderedCuts s.input (oldEdge s) portID v e s.label s.perm seedName s.orient (0,false) q edgeID

/-- The complete bank installed at all actual retained and newly born sites on this histogram. -/
noncomputable def privatePrograms : Site.Programs (s.result e q).pack.layout := by
  let previous : s.input.layout.Site → Site := fun v => (old v.1 v.2).program
  let actual := roundSites e s.input s.label s.perm s.orient (0,false) q seedName position
    siteID edgeID portID previous (cuts e s q edgeID portID seedName)
  intro v
  rcases v with v | fresh
  · let prior := old v.1 v.2
    have size := prior.size.trans (s.input_incoming v.1 v.2).symm
    exact ⟨prior.birth,actual (.inl v),
      orderedRetention e s.input s.label s.perm seedName s.orient (0,false) q v (oldEdge s) edgeID portID prior.retention size,rfl⟩
  · exact Site.Lineage.start (actual (.inr fresh))
      (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q seedName position
        siteID edgeID portID previous _ (.inr fresh))

end Stage

section Storage

variable {E : ℕ} {Q : Type} {widths : Q → ℕ} (p saved : PlacedPack D Q widths K I d)
    (edges : p.pack.layout.Edge ↪ Fin E) (stored : saved = p.dense edges)

end Storage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames)

/-- The site, port and seed rows of the actual public serializer on each selected output.
Its cable directory comes from the very same dense save as the state transition. -/
structure SiteRows where
  /-- Number of public site rows on this output. -/
  nSite : ∀ i (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Site injection emitted on that histogram. -/
  sites : ∀ i c (q : (F.stage i c).Index e), ((F.stage i c).result e q).pack.layout.Site ↪ Fin (nSite i c q)
  /-- Width of the current nested port directory. -/
  nPort : ℕ → ℕ
  /-- Rows of the actual current ports. -/
  ports : ∀ i, Port k P i ↪ Fin (nPort i)
  /-- Seed names used in this round's stable interval row order. -/
  seeds : ∀ i : Fin rounds, ((I → Deck (depth (i.val+1)+1)) × Bin i) → ℕ

variable (rows : F.SiteRows) (number : e.Entry → ℕ)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedTaskWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- Place all task-produced outputs after the last input address. -/
def Layout.windows (l : Layout) (limit scratchWidth burstWidth : ℕ) : Layout :=
  { l with
    calls := limit
    tasks := limit+3*l.cells
    scratch := limit+3*l.cells+7*l.cells
    bursts := limit+3*l.cells+7*l.cells+scratchWidth*l.cells
    scratchStride := scratchWidth
    burstStride := burstWidth }

/-- End of the final length-only arena. -/
def Layout.windowsEnd (l : Layout) (limit scratchWidth burstWidth : ℕ) : ℕ :=
  limit+3*l.cells+7*l.cells+scratchWidth*l.cells+burstWidth*l.cells

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords

variable {a C cap d t : ℕ} {R B U V E Orig : Type}

/-- One anchor for every physical site ID, one spare anchor for all inactive
source slots, then the complete frozen history and the final incidence bindings. -/
abbrev Slot (a : ℕ) (R U : Type) := Fin a ⊕ Option (R ⊕ U)

/-- Public scalar field roles at a physical row piece: final bit and box
offsets followed by the immutable numerically encoded record columns. -/
abbrev Field (cap : ℕ) := Bool ⊕ Fin cap

/-- The global chronological order of public rows, with a separate anchor
slot for every physical private/public box table. -/
def roster (a : ℕ) (S : Schema R B) (L : Schema U V) : List (Slot a R U) :=
  (List.finRange a).map Sum.inl ++ [.inr none] ++ S.rows.map (fun r => .inr (some (.inl r))) ++
    L.rows.map (fun r => .inr (some (.inr r)))

/-- Active-owner interpretation of the native enable and sparse public owner words. -/
def name (a : ℕ) (x : Pins R B d → Bool) (r : R) : Option (Fin a) :=
  if h : x (.inl (r,.inl ())) ∧ owner x r < a then some ⟨owner x r,h.2⟩ else none

/-- Destination site of every real history piece; the spare slot carries padding. -/
def siteOf (x : Pins R B d → Bool) (y : Pins U V t → Bool) : Slot a R U → Option (Fin a)
  | .inl i => some i
  | .inr none => none
  | .inr (some (.inl r)) => name a x r
  | .inr (some (.inr u)) => name a y u

/-- Positional scalar operands of an immutable physical row, inside the
fixed common scalar alphabet of the private initializer. -/
def pin (ts : List Kind) (room : ts.length≤cap) (i : Fin ts.length) : Field cap := .inr (i.castLE room)

/-- Frozen historical records receive both final prefixes. Absolute final wire
bindings read the same finite tagged ABI with their original absolute operands. -/
def format (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ r, (L.tags r).length≤cap) : Slot a R U → List (RecordCode (Field cap))
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [(Stored.fromTags (S.tags r) (pin _ (sh r))).placed
      (.field (.inl false)) (.field (.inl true))]
  | .inr (some (.inr u)) => [Stored.fromTags (L.tags u) (pin _ (lh u))]

/-- Actual static template for the joined public geometry stage. Each original
opaque table is placed once, at its site anchor, independently of all row copies. -/
def template (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (privateWires : Fin (C+1) → E) (reports : Fin (C+1) → List (List E)) :
    Template E (Field cap) Orig (roster a S L).length (C+1) where
  boxes i := ((roster a S L).get i).elim boxes (fun _ => [])
  format i := format S L sh lh ((roster a S L).get i)
  privateWires := privateWires
  reports := reports

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyReportDriver
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyOperandArray

/-- Read one word of the public control structure reached through frame slot 92. -/
def readControl (dst : Reg) (n : Fin 256) : Code := .block [.constant 60 n,
  .binary .add 60 2 60,.load dst 60]

/-- Physical layout and initial output cursors, before visiting the first owned cell. -/
def prepareSetup : Code := .block [readFrame 2 60 61 92,readControl 0 17,
  readFrame 1 60 61 90,.constant 60 6,.binary .mul 1 1 60,.binary .add 1 0 1,
  readControl 3 19,readFrame 9 60 61 95,readControl 10 27,readControl 11 22,readFrame 12 60 61 81,
  readControl 17 23,readControl 23 24,.binary .add 23 17 23,
  readControl 20 25,readFrame 30 60 61 44,readControl 31 26,.constant 32 0]

/-- Load a scalar from the current row and advance its public cursor by one word. -/
def consume (cursor dst : Reg) : Code := .block [.load dst cursor,.binary .add cursor cursor 63]

/-- Read the independently prepared six-word owned-cell header. The canonical count
region precedes all weighted use flags, and the private and external cursors differ
by the private assignment prefix. -/
def enterCell : Code := .block [.constant 63 1,.constant 60 6,consume 0 7,
  consume 0 22,consume 0 4,consume 0 15,consume 0 5,consume 0 6,
  .binary .add 24 15 4,.binary .mul 61 10 11,.binary .add 24 24 61,
  .binary .add 22 22 4,.copy 4 22,.binary .mul 5 5 60,.binary .add 5 3 5,
  .binary .mul 6 6 60,.binary .add 6 3 6,readControl 28 12,readControl 61 13,
  .binary .mul 61 7 61,.binary .add 28 28 61,.copy 8 28,.constant 29 0,.constant 21 0]

/-- The six public fields contain an actual delivered source address, clone count,
bottom lane base/stride/capacity, and beginning of the staged lanes. -/
def enterBundle : Code := .block [.constant 63 1,consume 5 16,consume 5 21,consume 5 25,
  consume 5 26,consume 5 27,consume 5 19,.binary .add 16 16 23]

/-- Preserve the packed metadata of every processed bundle until the tally materializer
has performed all its indirect reads. -/
def advancePacked : Code := .block [.load 60 20,.constant 61 3,.binary .mul 60 60 61,
  .constant 61 1,.binary .add 60 60 61,.binary .add 20 20 60]

/-- Decode the delivered positions, write the private checker bindings and the actual
use operands, then reserve the packed fields for their later indirect reads. -/
def bundleKernel : Code := .block [.seq TallySidecar.decode Packing.BottomReports.Writer.program,
  writer .unary,advancePacked]

/-- Read one retained bottom bundle and compile its supplemental records. -/
def bundleReports : Code := .seq enterBundle bundleKernel

/-- Install the true supplement row/word counts and compact tail width for this cell.
Restore the bit cursor to the start of the count-and-use region for the one guess pass. -/
def publishCell : Code := .block [.constant 63 1,readControl 60 14,.constant 61 2,
  .binary .mul 61 61 7,.binary .add 60 60 61,.store 60 29,.binary .add 60 60 63,
  .binary .sub 61 28 8,.store 60 61,.binary .sub 18 22 4,readControl 60 7,
  .binary .add 60 60 7,.store 60 18,.copy 22 4]

/-- Emit the count descriptors and all original-bundle bindings, before sampling the report tail. -/
def cellPrefix : Code := .block [enterCell,writer .count,.whileLt 5 6 bundleReports]

/-- Zero-bundle cells still contain all their genuine gadget count fields. -/
def cellReports : Code := .seq cellPrefix (.seq publishCell guessReports)

/-- The entire native preparation runs before typed task construction and all private calls. -/
def prepareCellReports : Code := .block [prepareSetup,.whileLt 0 1 cellReports,writeFrame 32 60 61 35]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedTapeRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Common one-copy tape width, independent of the verifier and its private routes. -/
noncomputable def seedDescriptionWidth (n r q depth H bodyCap : ℕ) :=
  H + bodyCap + H*(1 + 3*seedSiteCapacity n r q depth)

theorem batch_mono {r n : ℕ} (hn : 1 ≤ n) {v w : ℝ} (small : v ≤ w)
    (rmax : (r:ℝ) ≤ 2^((n:ℝ)^v)) : (r:ℝ) ≤ 2^((n:ℝ)^w) :=
  rmax.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn) small))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankLocalPopulation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep Epoch InheritedBank
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
local notation3 (prettyPrint := false) "G" => (output e p bin perm positive first q).layout

/-- Every bit of the original bin is present at one of its retained source
incidences in the chosen region, including loops and cables split across bands. -/
theorem population_le_sewn_region (prior payload : (G).Site → ℕ) (test : (G).Site → Prop) (a : S)
    (hsrc : ∀ z, bin z = some a → test (.inl (p.layout.src z))) :
    count p.layout bin a ≤ localRecords G true prior payload test := by
  classical
  let sourceMass (v : p.layout.Site) := ∑ z, if bin z = some a ∧ p.layout.src z = v then p.layout.width z else 0
  have partition : (∑ v, sourceMass v) = count p.layout bin a := by
    rw [count_eq_sum]
    unfold sourceMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : bin z = some a <;> simp [h]
  let charge (v : (G).Site) := localRecords G true prior payload (· = v)
  have hsource (v : p.layout.Site) : sourceMass v ≤ if test (.inl v) then charge (.inl v) else 0 := by
    by_cases ht : test (.inl v)
    · rw [ite_eq_left ht]
      have hinc : sourceMass v ≤ incidentWidth p.layout v := by
        unfold sourceMass incidentWidth
        rw [←Finset.sum_subtype (s := Finset.univ.filter (fun z : p.layout.Edge =>
          p.layout.src z = v ∨ p.layout.dst z = v)) (p := fun z => p.layout.src z = v ∨ p.layout.dst z = v)
          (fun z => by simp) p.layout.width, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro z _
        split_ifs <;> simp_all
      apply hinc.trans ((output_incidentWidth_le e p bin perm positive first q v).trans _)
      have hi := payload_incoming_le G prior payload (.inl v) (· = .inl v) rfl
      exact ((Nat.le_add_right _ _).trans_eq (incoming_eq_widths G (.inl v)).symm).trans
        ((Nat.le_add_left _ _).trans hi)
    · rw [ite_eq_right ht]
      apply Nat.le_zero.mpr
      apply Finset.sum_eq_zero
      intro z _
      split
      · next hz => exact False.elim (ht (hz.2 ▸ hsrc z hz.1))
      · rfl
  let region := Finset.univ.filter test
  have repr : (fun z => id z ∈ region) = test := by funext z; simp [region]
  have hr := localRecords_near G true prior payload id region
  rw [repr] at hr
  calc count p.layout bin a = ∑ v, sourceMass v := partition.symm
       _ ≤ ∑ v, if test (.inl v) then charge (.inl v) else 0 := Finset.sum_le_sum (fun v _ => hsource v)
       _ ≤ ∑ z : (G).Site, if test z then charge z else 0 :=
         Finset.sum_le_sum_of_injOn (fun v : p.layout.Site => (Sum.inl v : (G).Site)) Sum.inl_injective.injOn
           (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
       _ = ∑ z ∈ region, localRecords G true prior payload (fun w => id w = z) := by simp only [region,Finset.sum_filter,charge,id_eq]
       _ = localRecords G true prior payload test := hr.symm

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  Epoch Packing Packing.Inherited Packing.InheritedProfile

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {I B : Type} [Fintype I] [Fintype B]

/-- The neighbor count is fixed before all depths and all measured stages.
The conclusion bounds the original, pre-clipping bin population by the
*output* tile's physical expanded cap. -/
theorem measured_population_cap (h : ℝ) : ∃ V : ℕ, ∀ {k d d' : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I d) (s : Stage m B d' child)
    {ν u v : ℝ} (_measure : s.Measurements hk h ν u v) (q : s.Index e)
    (prior payload : s.input.layout.Site → ℕ) (M : ℕ),
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun z => productTileName d' ((s.result e q).site z)) prior payload M →
    ∀ a, count s.input.layout s.label a ≤ V*M := by
  obtain ⟨V,hV⟩ := OAI.Computability.BorderVNP.Shortening.CombiningStep.nearby_tiles (I := I) (ρ := h)
  refine ⟨V,?_⟩
  intro k d d' P _ bits hk child s ν u v measure q prior payload M cap a
  obtain ⟨near,hcard,hnear⟩ := hV d'
  let G := (s.result e q).pack.layout
  let tile (z : G.Site) := productTileName d' ((s.result e q).site z)
  let old : G.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : G.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks s.input.layout s.label s.perm m z.1) (q z.1).val z.2)
  have sources (c : s.input.layout.Edge) (hc : s.label c = some a) : tile (.inl (s.input.layout.src c)) ∈ near a.1 := by
    obtain ⟨_,ht,hd⟩ := measure.midpoint c a hc
    have hlen := s.placed.bin_length c a hc
    have fit := (measure.fits.1 a).2
    have close : dist (s.placed.old (s.input.layout.src c)) (measure.oldMid c) ≤ h := by
      rw [dist_comm]
      linarith only [hd,hlen,fit]
    exact ht ▸ hnear _ _ close
  have hr := population_le_sewn_region e s.input s.label s.perm s.orient (0,false) q old pay (fun z => tile z ∈ near a.1) a sources
  apply (hr.trans_eq (localRecords_near G true old pay tile (near a.1))).trans
  have bound := Finset.sum_le_sum (s := near a.1) (fun t _ => cap t)
  exact bound.trans (by simpa using Nat.mul_le_mul_right M (hcard a.1))

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

open scoped Classical

variable {σ : Type*} [Fintype σ] {s : Shape} {w : ℕ}

/-- Reuse the old width rectangle and route one shared zero to every reserved
intermediate site. Unused old rows retain their previous zero words. -/
noncomputable def subdivision (extra : ℕ) (prev : Frame σ (Fin s.sites × Fin w)) :
    Frame σ (Fin (s.subdivide extra).sites × Fin w) :=
  (parallelFrame prev OAI.Computability.BorderVNP.Packing.BankJoint.zero).select fun z =>
    match finSumFinEquiv.symm z.1 with
    | .inl i => .inl (i,z.2)
    | .inr _ => .inr ()

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.BoxRoster

open Crossing Shortening.PublicCapacity CellSparse
open scoped Classical

/-- Extend the static padded site array to the new relay rectangle. -/
def subdivided {s : Shape} {α : Type*} (extra : ℕ) (known : Fin s.sites → List α)
    (i : Fin (s.subdivide extra).sites) :=
  if h : i.val < s.sites then known ⟨i.val,h⟩ else []

variable {D np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {s : Shape} (rows : Rows s N) (route : N.WireRoutes) (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)
    (ports : P ↪ Fin np) (prior : Site.Programs N) (known : Fin s.sites → List (List Factor))

end Packing.Inherited.BoxRoster

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankCircuit BankPacket CellSparse Word
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)

/-- The fixed native hook program, including its enable and destination columns. -/
noncomputable def native := (exists_frame e seed F counts cut occupied).choose

variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C324 := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C324 e p bin perm positive first q).Site → Fin C) (aux : (G_C324 e p bin perm positive first q).Site → ℕ)



variable {x : σ → Bool} (rep : Represents (G_C324 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
  (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (room : ∀ v, incoming (G_C324 e p bin perm positive first q) v < 2^w)
variable (names : S → ℕ) (a : S) (i : Fin D) (z : {z : p.layout.Edge // bin z = some (perm i a)}) (src : Bool)






variable (hcount : value (fun j => counts.eval x (a,none,j)) = blocks p.layout bin perm m a)
variable (hcut : ∀ field, value (fun j => cut.eval x ((oldEdge z.val,some (i,true)),field,j)) =
  CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (i,true))) field)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedHookLive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m old binBits w : ℕ} [NeZero D] {S : Type} [Fintype S] {σ : Type*} [Fintype σ]
variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm S)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))

/-- The actual allocator's three public fields on every represented old input. -/
def ComputesCuts : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option S) (slot : N.Edge ↪ Fin old)
    (x : σ → Bool), PublicPopulation.Represents pop N bin slot binCode x →
      (∀ a, count N bin a < 2^w) → (∀ z, value (x ∘ pop.width (slot z)) = N.width z) →
      ∀ z b field, value (fun j => cut.eval x ((slot z,b),field,j)) =
        field.read (CutCircuit.liveDescriptor N slot bin perm m (fun a => (binCode a).val) z b)

/-- Existence and true gate budget of the one shared population, pool, and clipping pass.
The saved layout, charges, and all future profile branches follow this choice. -/
theorem exists_shared_cut (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C exp : ℕ, ∀ (old binBits w : ℕ) {S : Type} {σ : Type*} [Fintype S] [Fintype σ]
      (pop : PublicPopulation.Pins (Fin old) σ binBits w) (binCode : S ↪ Fin (2^binBits))
      (perm : Fin D → Equiv.Perm S), ∃ cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w),
        cut.size ≤ (PublicPopulation.offsets pop).size +
          PoolCircuit.scatterCost (Fintype.card S) old D C exp binBits w +
          old*Fintype.card (Band D)*(48*w) + 1 + old*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ComputesCuts (m := m) pop binCode perm cut :=
  CutCircuit.live_cut_frames D m hm

variable {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {n sites np C d h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

noncomputable abbrev dense := densePack p slot
noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev priorID := CutCircuit.denseRows p.layout slot
noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (dense p slot) (which p slot bin) perm)
noncomputable abbrev G_C325 := (output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q).layout
variable (oldSite : (dense p slot).layout.Site ↪ Fin sites) (portID : P ↪ Fin np)
variable (cell : (G_C325 perm e p slot bin positive first q).Site → Fin C)
variable (aux : (G_C325 perm e p slot bin positive first q).Site → ℕ)









end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals
open DirectoryCircuit PackedHistoryCircuit.Normalized ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m M w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D M w)
variable (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ)

/-- The two compiled outputs on the shared native register assignment. -/
structure OperandPass where
  /-- Span, start and ordinal of each physical clipped cable band. -/
  cut : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w)
  /-- The computed number of matched blocks and each guessed histogram count. -/
  counts : Frame σ (A × Option (Fin e.count) × Fin w)
  /-- This very clipping pass satisfies the shared terminal-hook contract. -/
  clips : InheritedHook.ComputesCuts (m := m) (mapPins selectPin O.pop) O.code O.perm cut
  /-- Count words read the measured bin and its assigned guessed input. -/
  histogram : ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ Fin M) (x : σ → Bool), PublicPopulation.Represents (mapPins selectPin O.pop) N bin slot O.code x →
    (∀ a, count N bin a < 2^w) →
    (∀ a, value (fun j => counts.eval x (a,none,j)) = blocks N bin O.perm m a) ∧
      ∀ a u j, counts.eval x (a,some u,j) = x (guess a u j)

/-- Both true circuits have one common coefficient and degree fixed before the seed alphabet,
sparse row count, input pins and address width. The number of public sites does not enter
either of these source scans. -/
theorem exists_operandPass (hm : 0 < m) :
    ∃ G p : ℕ, ∀ {M w : ℕ} {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ]
      (O : Operands I A D M w) (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      ∃ run : OperandPass e O selectPin guess, ∀ L,
        1≤L → Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L → w+Nat.clog 2 (e.count+1)+1 ≤ L →
        run.cut.size+run.counts.size ≤ (M+Fintype.card A+1)*G*L^p := by
  obtain ⟨C,j,cuts⟩ := InheritedHook.exists_shared_cut D m hm
  obtain ⟨F,k,counts⟩ := histogram_frames e hm
  obtain ⟨G,p,budget⟩ := round_cost_polylog e C j F k 0 0
  refine ⟨G,p,?_⟩
  intro M w I A σ _ _ _ O selectPin guess
  let pop := mapPins selectPin O.pop
  obtain ⟨cut,cutSize,correct⟩ := cuts M O.keyBits w pop O.code O.perm
  obtain ⟨hc,countSize,read⟩ := counts M O.keyBits w pop O.code O.perm guess
  let result : OperandPass e O selectPin guess := ⟨cut,hc,correct,fun N bin slot x represented room => by
    obtain ⟨blocks',digits⟩ := read N bin slot x represented room
    exact ⟨fun a => by simpa only [blocks,CutCircuit.dense_count] using blocks' a,digits⟩⟩
  refine ⟨result,?_⟩
  intro L hL hkey hword
  have h := budget M 0 O.keyBits w 0 L pop O.code hL (by omega) hkey hword
  simp only [Nat.zero_add] at h
  apply le_trans _ h
  change cut.size + hc.size ≤ _
  unfold roundSourceCost
  omega

/-- The fixed coefficient of the two physical source scans. -/
noncomputable def passCoefficient (hm : 0 < m) := (exists_operandPass e hm).choose

/-- The fixed logarithmic degree of the two physical source scans. -/
noncomputable def passDegree (hm : 0 < m) := (exists_operandPass e hm).choose_spec.choose

/-- The actual clipping and histogram circuits selected once for these source and guess pins. -/
noncomputable def selectedPass (hm : 0 < m) : OperandPass e O selectPin guess :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose

variable {D' lev prior copies sites rows seeds w' : ℕ} [NeZero D']
variable {e' : PaidIdentity K D' m} {B Input Shared : Type} [Fintype B] [Fintype Input] [Fintype Shared]
variable {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D' P bits K (Cube D') prior}
variable {op : Operands Input ((Cube D' → Deck (lev+1)) × B) D' rows w'}
variable {pins : op.Pin → Shared} {histogramPins : ((Cube D' → Deck (lev+1)) × B) → Fin e'.count → Fin w' → Shared}
variable (run : OperandPass e' op pins histogramPins) (s : Stage m B lev child)
variable (old : (raw child).layout.Site ↪ Fin sites) (slot : (raw child).layout.Edge ↪ Fin rows)
variable (seed : ((Cube D' → Deck (lev+1)) × B) ≃ Fin seeds) (y : Input → Bool) (x : Shared → Bool)
variable (selected : op.OnStage e' s old slot seed y) (assigned : x ∘ pins = op.frame.eval y)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBoxRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Capacity of the private one-copy tape's relative addresses and its stored fine factors.
The incoming bank counts both ends of each possible directed channel and the single grouped port. -/
noncomputable def seedBoxCapacity (n r q depth degree : ℕ) :=
  5*seedSiteCapacity n r q depth + GridHosts.inputBlockWidth r n q depth +
    2*degree*seedChannelWidth n r q depth

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedCellRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement
open Shortening Finset Diagonal.ExternalSew Inherited InheritedBank
open scoped Classical

variable {R r t pins link inner n D : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (q depth : ℕ)
    (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The actual repeated, grouped input network on which the bottom private
box and all subsequent physical bounds are installed. -/
noncomputable abbrev seedBundle (copies : ℕ) :=
  (wiredGrid G q depth order position).groupedRepeat
    (fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth) order copies

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedCellDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (copies : ℕ)





end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

/-- Number of immutable tag words of all declared row pieces, in chronological
order. Inactive rows are included because they still occupy source columns. -/
def tagWords (S : Schema R B) := (S.rows.map fun r => (S.tags r).length).sum

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))



/-- Public source volume in physical input units: original site anchors, both
chronological row tapes, cell report words, and the one-copy box directories. -/
def sourceVolume [Fintype E] :=
  1+a+C+S.rows.length+tagWords S+L.rows.length+tagWords L+Fintype.card E+
    (∑ i, (boxes i).length)+(∑ i, (boxWords (boxes i)).length)+
      ∑ c, (1+((rep c).map fun row => 1+row.length).sum)

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBirthTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Shortening Shortening.StaticRows Crossing BankPacket BankJoint CellSparse ParseBatchSort VPVNP.VerifierNetwork

open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} {σ : Type*} [Fintype S] [Fintype σ] {n d w : ℕ} (seed : S ↪ Fin n) (old : ℕ)
    (packet : Frame σ (S × Output e first × Fin w)) (fit : siteCapacity e old n ≤ 2^d) (x : σ → Bool)
    (raw : S → Raw e → ℕ)
    (words : ∀ a z, value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (raw a) z.1))[z.2.val]?.getD 0)

local notation3 (prettyPrint := false) "out₀" => (frame (d := d) e first seed old packet).eval x
local notation3 (prettyPrint := false) "schema₀" => schema e first S w

omit [Fintype S] in
theorem slot_injective : Function.Injective (fun sv : S × TemplateSite e => (slot e seed old sv).val) := by
  rintro ⟨a,v⟩ ⟨b,t⟩ h
  have hh := Fin.ext h
  change finSumFinEquiv (.inr (finProdFinEquiv (seed a,Fintype.equivFin _ v))) =
    finSumFinEquiv (.inr (finProdFinEquiv (seed b,Fintype.equivFin _ t))) at hh
  have he := finProdFinEquiv.injective (Sum.inr.inj (finSumFinEquiv.injective hh))
  exact Prod.ext (seed.injective (congrArg Prod.fst he)) ((Fintype.equivFin _).injective (congrArg Prod.snd he))

include fit words in
theorem piece (key : ℕ) (z : S × TemplateSite e) :
    (List.ofFn fun i : Fin (rows e first z.2).length => (⟨z,i⟩ : Row e first S)).filterMap
      (fun r => if out₀ (.inl (r,.inl ())) ∧ owner out₀ r = key then some ((schema₀).read out₀ r) else none) =
      if (slot e seed old z).val = key then (emitted e first (raw z.1) z.2).map marked else [] := by
  let R := rows e first z.2
  let select (i : Fin R.length) : Row e first S := ⟨z,i⟩
  let emit := fun r : RecordCode (Operands e z.2) => marked (r.read (fun i => word e (raw z.1) (pin e z.2 i)))
  have hr (i : Fin R.length) : (schema₀).read out₀ (select i) = emit R[i] :=
    read e first S out₀ raw (fun a t => by simpa only [payload] using words a t) (select i)
  rw [show (List.ofFn select) = (List.finRange R.length).map select from List.ofFn_eq_map,List.filterMap_map]
  by_cases h : (slot e seed old z).val = key
  · rw [ite_eq_left h]
    have hm : (fun i : Fin R.length => if out₀ (.inl (select i,.inl ())) ∧ owner out₀ (select i) = key
        then some ((schema₀).read out₀ (select i)) else none) = fun i => some (emit R[i]) := by
      funext i
      rw [active,owner_value e first seed old packet fit,hr]
      simp [select,h]
    simp only [Function.comp_def]
    rw [hm]
    change (List.finRange R.length).filterMap (some ∘ (fun i => emit R[i])) = _
    rw [List.filterMap_eq_map]
    simp only [List.finRange,List.map_ofFn,Function.comp_def,emitted,List.map_map,emit,R]
    exact List.ofFn_getElem_eq_map R emit
  · rw [ite_eq_right h,List.filterMap_eq_nil_iff]
    intro i _
    simp only [Function.comp_apply,active,owner_value e first seed old packet fit,true_and,select,ite_eq_right h]

include fit words in
/-- Every intrinsic main record appears at its genuine public seed owner, in the exact frozen template order. -/
theorem at_seed (a : S) (v : TemplateSite e) :
    (schema₀).atSite out₀ (siteSlot e old (seed a) v).val = (emitted e first (raw a) v).map marked := by
  let enum := (Fintype.equivFin (S × TemplateSite e)).symm
  let sites := List.ofFn enum
  have hd : sites.Nodup := List.nodup_ofFn.mpr enum.injective
  have hm : (a,v) ∈ sites := List.mem_ofFn.mpr ⟨enum.symm (a,v),enum.apply_symm_apply _⟩
  rw [Schema.atSite]
  change (sites.flatMap _).filterMap _ = _
  rw [List.filterMap_flatMap]
  simp_rw [piece e first seed old packet fit x raw words]
  change (sites.flatMap fun z => if (slot e seed old z).val = (slot e seed old (a,v)).val then
    (emitted e first (raw z.1) z.2).map marked else []) = _
  simp_rw [(slot_injective e seed old).eq_iff]
  simpa only [ite_eq_left hm] using OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.flat_single sites (a,v) (fun z => (emitted e first (raw z.1) z.2).map marked) hd

include fit in
/-- A retained old site receives no rows from the main birth rectangle. -/
theorem at_old {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) (oldSite : p.layout.Site ↪ Fin old)
    (v : p.layout.Site) :
    (schema₀).atSite out₀ (siteRows e p oldSite seed (.inl v)).val = [] := by
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r _
  have hn : (slot e seed old r.1).val ≠ (siteRows e p oldSite seed (.inl v)).val := by
    intro h
    have he : siteRows e p oldSite seed (.inr ⟨r.1.1,r.1.2⟩) = siteRows e p oldSite seed (.inl v) := Fin.ext h
    have hc := (siteRows e p oldSite seed).injective he
    cases hc
  simp [active,owner_value e first seed old packet fit,hn]

end Packing.Inherited.FrozenTape.Birth

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenBirthSection
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Birth

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
open InheritedProfile BankSite BankJoint ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open CellSparse ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)
    {S : Type} [Fintype S] {n s d w : ℕ} (seed : S ↪ Fin n) (code : Fin (siteCapacity e s n) ↪ Fin (2^d))
    {σ : Type*} [Fintype σ] (packet : Frame σ (S × Output e first × Fin w))

noncomputable def codedLiteral (r : Row e first S) : Unit ⊕ Fin d → Bool
  | .inl _ => true
  | .inr b => (numberWords d).symm (code (slot e seed s r.1)) b

/-- Constant directory keys and direct wiring of the already compiled seed
packet words. The source packet frame is shared by all the output rows. -/
noncomputable def codedFrame : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d) :=
  let keys := (Frame.initial (id : σ → σ)).step fun r : Row e first S × (Unit ⊕ Fin d) =>
    .const (codedLiteral e first seed code r.1 r.2)
  parallelFrame keys packet

/-- A constant flag and fixed-width key for each native row. -/
theorem codedFrame_size : (codedFrame e first seed code packet).size ≤
    Fintype.card (Row e first S)*(1+d)+packet.size := by
  have h := Frame.step_size_le (Frame.initial (id : σ → σ))
    (fun r : Row e first S × (Unit ⊕ Fin d) => StatementCircuit.Expr.const (codedLiteral e first seed code r.1 r.2))
    1 (fun _ => le_rfl)
  simp only [Frame.initial_size,zero_add,Fintype.card_prod,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,mul_one] at h
  unfold codedFrame
  rw [parallelFrame_size]
  exact Nat.add_le_add_right h _

theorem coded_active (x : σ → Bool) (r : Row e first S) :
    (codedFrame e first seed code packet).eval x (.inl (r,.inl ())) = true := by
  simp [codedFrame,codedLiteral,StatementCircuit.Expr.eval]

/-- This row's enable and owner name are the actual ones in the physical directory. -/
theorem coded_owner (x : σ → Bool) (r : Row e first S) :
    owner ((codedFrame e first seed code packet).eval x) r = (code (slot e seed s r.1)).val := by
  simp [owner,codedFrame,codedLiteral,StatementCircuit.Expr.eval,value_encode]

theorem coded_at (x : σ → Bool) (key : Fin (siteCapacity e s n)) :
    (schema e first S w).atSite ((codedFrame e first seed code packet).eval x) (code key).val =
      (schema e first S w).atSite ((frame (d := d) e first seed s packet).eval x) key.val := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  rw [Schema.atSite,Schema.atSite]
  apply List.filterMap_congr
  intro r _
  have h : (schema e first S w).read ((codedFrame e first seed code packet).eval x) r =
      (schema e first S w).read ((frame (d := d) e first seed s packet).eval x) r := by
    simp only [Schema.read,codedFrame,frame,parallelFrame_eval_inr]
  simp only [coded_active,active,coded_owner,owner_value e first seed s packet fit,true_and,Fin.val_inj,
    code.injective.eq_iff,h]

variable [NeZero D] {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool)
    (q : Counts e p bin perm) (oldSite : p.layout.Site ↪ Fin s) {ne np : ℕ}
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- The immutable seed packets form the exact main section on all real sewn
sites, with no live owner outside the directory's physical image. -/
theorem successor_section (x : σ → Bool)
    (words : ∀ a (z : Output e first), value (fun j => packet.eval x (a,z,j)) =
      (Packet.fieldList Packet.record (emitted e first (relativeRaw e p bin perm positive first q a edgeID portID)
        z.1))[z.2.val]?.getD 0) :
    (schema e first S w).Section ((codedFrame e first seed code packet).eval x)
      ((siteRows e p oldSite seed).trans (code.trans Fin.valEmbedding))
      (birthRows e p bin perm positive first q edgeID portID) := by
  have fit : siteCapacity e s n ≤ 2^d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code code.injective
  constructor
  · intro r _ _
    exact ⟨.inr ⟨r.1.1,r.1.2⟩,coded_owner e first seed code packet x r⟩
  · rintro (v|⟨a,v⟩)
    · exact (coded_at e first seed code packet x _).trans (at_old e first seed s packet fit x p oldSite v)
    · exact (coded_at e first seed code packet x _).trans
        (at_seed e first seed s packet fit x _ words a v)

section Compile

variable {k u C h : ℕ} (F : Fields (siteCapacity e s n) (edgeCapacity e k n) u C d h w σ)
    (counts : Frame σ (S × Option (Fin e.count) × Fin w))

/-- A single finite circuit, chosen before the geometry and histogram, realizes
the complete main section at the keys stored in the actual public field frame. -/
theorem exists_mainSection (hm : 0 < m) :
    ∃ f : Frame σ (Pins (Row e first S) (S × Output e first × Fin w) d),
      f.size ≤ Fintype.card (Row e first S)*(1+d) + (counts.size+(Views.frame F).size+6+Fintype.card S *
        ((adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2))) ∧
      ∀ {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
        (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
        (oldSite : p.layout.Site ↪ Fin s) (oldEdge : p.layout.Edge ↪ Fin k) (portID : P ↪ Fin u),
        let G := (output e p bin perm positive first q).layout
        let site := siteRows e p oldSite seed
        let edge := outputRows e p bin perm positive first q oldEdge seed
        ∀ (cell : G.Site → Fin C) (aux : G.Site → ℕ) (x : σ → Bool), Represents G cell aux site edge portID F x →
          (∀ a i, value (fun j => counts.eval x (a,i,j)) = i.elim (blocks p.layout bin perm m a) (q a).val) →
          ∀ (prior payload : p.layout.Site → ℕ) (M : ℕ),
          (∀ c, localRecords G true (Sum.elim prior (fun _ => 0))
            (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
            (fun v => cell v = c) ≤ M) →
          addressCoefficient e first * (BankCharges.bound e * M + M + 1) < 2^w →
          (schema e first S w).Section (f.eval x) (site.trans (F.sites.trans Fin.valEmbedding))
            (birthRows e p bin perm positive first q edge portID) := by
  obtain ⟨packets,hsize,hword⟩ := exists_seedPackets e first hm seed F counts
  refine ⟨codedFrame e first seed F.sites packets,
    (codedFrame_size e first seed F.sites packets).trans (Nat.add_le_add_left hsize _),?_⟩
  intro P _ bits p bin perm positive q oldSite oldEdge portID G site edge cell aux x rep hist prior payload M cap room
  exact successor_section e first seed F.sites packets p bin perm positive q oldSite edge portID x
    (hword p bin perm positive q oldSite oldEdge portID cell aux x rep hist prior payload M cap room)

end Compile

end Packing.Inherited.FrozenTape.Birth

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

/-- Aliases to the emitted cable rows, with constant bits for the stable
external attachment pointers. Singleton-site incidence ignores the owner
and staging-width selectors. -/
def endpointFields : Fields V E n 1 k 0 w (σ ⊕ Bool) where
  sites := Fin.castLEEmb vf
  cells := Fin.castLEEmb (by decide)
  owner _ _ := .inr false
  ptr
    | .inl (.inl i),j => .inl (read (.inr (i,.inr (true,j))))
    | .inl (.inr i),j => .inl (read (.inr (i,.inr (false,j))))
    | .inr i,j => .inr ((host i).testBit (k-1-j.val))
  edgeWidth i j := .inl (read (.inr (i,.inl j)))
  auxWidth _ _ := .inr false
  portWidth i j := .inr ((width i).testBit (w-1-j.val))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSeedTape
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited InheritedBank Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped BigOperators Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance seedTapeDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "V₀" => GridHosts.tileCount q depth
local notation "width₀" => fun _ : Fin V₀ => GridHosts.inputBlockWidth r n q depth



local notation "H₀" => seedChannelWidth n r q depth



/-- The true public one-copy grid seen by the sparse-bank initializer, with one
common-width external word at each tile. -/
noncomputable abbrev seedGrouped :=
  grouped (H := H₀) (src := fun e : (Fin q → Deck (depth+2)) × Direction q => e.1)
    (dst := fun e => e.1 * step q (depth+2) e.2) (W.routedFine position) (cell position W.route) position width₀ order

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBaseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- Uniform bound on one plus the original public local record count. -/
def seedPublicBase (degree : ℕ) := 1036*(2*degree+2)+2*degree+4

/-- Uniform bound on one plus the original expanded local record count,
including the full private delivery charged once per repeated copy. -/
def baseMass (degree cap H copies dB : ℕ) :=
  seedPublicBase degree + 12 + 810487*cap + copies*(2*cap+dB+(2*degree+1)*H)

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Use the same decision for product-deck equality in the routed grid and its incidence tests. -/
noncomputable local instance seedBaseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _









variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)



variable (copies dB : ℕ)




end Packing.DeckGrid.WiredWitness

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
local notation "T₀" => GridHosts.tileCount q depth
/-- The same equality used to enumerate the deck-grid incidence subtypes. -/
noncomputable local instance publicDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
variable (order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2)))
variable (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The public padded Cayley grid with its unique grouped port on each tile.
Its definition does not take a verifier witness or a stored private table. -/
noncomputable abbrev layout : Network D (Fin T₀) (fun _ => GridHosts.inputBlockWidth r n q depth) where
  Site := V₀
  Edge := V₀ × Direction q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst e := e.1 * step q (depth+2) e.2
  width _ := seedChannelWidth n r q depth
  attach := order
  position v := (position v).val
  in_ball v := (position v).property

variable {qe qa : ℕ} (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe) (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (copies : ℕ)
local notation "G₀" => layout n r order position
local notation "S₀" => seedSiteCapacity n r q depth


/-- True one-copy work stride of the public tile, including both padding areas. -/
noncomputable def stride (c : V₀) := bottomStride (3*S₀+incoming G₀ c) S₀

/-- The actual public birth directory, containing one five-field reference
and all nine-field ties in the evaluator's order. -/
noncomputable def rows (c : V₀) : List Record :=
  .box 0 0 copies (stride n r order position c) :: ties G₀ channels groups c copies (3*S₀) (stride n r order position c)

/-- Uniform largest stored scalar. It covers the single-copy stride and copy
multiplicity even when the expanded area of an empty bundle is zero. -/
noncomputable def scalarCap (n r q depth copies : ℕ) :=
  let K := seedBoxCapacity n r q depth (Fintype.card (Direction q))
  max 2 (max copies (max K (2*copies*K)))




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





end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open InheritedHook
open scoped Classical

variable {old D : ℕ}

abbrev Key (old D : ℕ) := Fin old ×ₗ (Fin D ×ₗ Bool)
def unpack (r : Key old D) : Row old D := (ofLex r |>.1,ofLex (ofLex r).2)

/-- One reserved row per old cable, direction, and orientation in public old-row order. -/
noncomputable def rows (old D : ℕ) : List (Row old D) :=
  (Finset.univ : Finset (Key old D)).sort.map unpack

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenHookTape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.HookTape

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedProfile InheritedHook BankSite BankJoint BankPacket CellSparse
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical FrozenTape
open scoped Classical

variable {D old w d : ℕ}

/-- The two base addresses, at ordinals three and six, move with their owning site. -/
def tags : List Kind := [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- Frozen payload pin indexed by the reserved row, one of nine scalar fields, and its bit. -/
abbrev Data (old D w : ℕ) := Row old D × Fin 9 × Fin w

/-- The static hook rectangle as a persistent nine-scalar tape. -/
noncomputable def schema (old D w : ℕ) : FrozenTape.Schema (Row old D) (Data old D w) :=
  ⟨rows old D,fun _ => tags,fun _ => w,fun r i j => (r,i,j)⟩

variable {σ : Type*} [Fintype σ] (f : Frame σ (Row old D × Column d w))

/-- Reordering the already emitted pins into the owner's frozen-tape interface costs no gates. -/
noncomputable def asTape : Frame σ (FrozenTape.Pins (Row old D) (Data old D w) d) :=
  f.select fun
    | .inl (r,.inl u) => (r,.inl u)
    | .inl (r,.inr j) => (r,.inr (.inl j))
    | .inr (r,i,j) => (r,.inr (.inr (i,j)))

variable [NeZero D] {m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n sites np C h : ℕ} (seed : S ↪ Fin n)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C341 := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G_C341 e p bin perm positive first q).Site → Fin C) (aux : (G_C341 e p bin perm positive first q).Site → ℕ)





variable {x : σ → Bool} (rep : Represents (G_C341 e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)
variable (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range (outputRows e p bin perm positive first q oldEdge seed))

end Packing.Inherited.HookTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
open DiagonalTallyCellReports Inherited
open scoped Classical

variable {s m n C g digits w : ℕ} {E I Orig : Type}

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Shared gate list exposing the computed report operands and the other
upstream public fields on the emitter's combined input alphabet. -/
noncomputable def joinFields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ ((Pin C g digits ⊕ E) × Fin w) :=
  (Crossing.parallelFrame (frame base) rest).select (fun z => z.1.elim (fun p => .inl (p,z.2)) (fun e => .inr (e,z.2)))

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d k w σ) {x : σ → Bool}
  (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
  (T : Template E I Orig s C) (rest : Frame σ (E × Fin w)) (owner : Fin s → Fin C)
  (localWords : Fin s → I → ℕ) (anchor : Fin s → Fin s)

include h fit

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateActive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

/-- Public slot of one old whole-word copy, using the unique source-side slot for an old loop. -/
noncomputable def nameOld (v : N.Site) : Placement.Row N v ↪ Old s.edges np where
  toFun
    | .inl z => .inl (old.edge z.val,decide (N.src z.val=v))
    | .inr p => .inr (portID p.val)
  inj' := by
    rintro (e | p) (f | q) h
    · exact congrArg Sum.inl (Subtype.ext (old.edge.injective (congrArg Prod.fst (Sum.inl.inj h))))
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

variable {C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)



variable (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionGateOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity Placement
open scoped Classical

/-- First all cable-side candidates in old ID order, then ports, then the interior relay rectangle. -/
def ordinal {m np extra : ℕ} : Row m np extra ≃ Fin ((m*2+np)+m*extra) :=
  let side := ((Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv)
  (((side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv).sumCongr finProdFinEquiv).trans finSumFinEquiv

variable {D np extra : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

omit [Fintype P] in
theorem increasing (v : N.Site) (a b : Placement.Row N v)
    (h : rowID N old.edge portID v a < rowID N old.edge portID v b) :
    ordinal (extra:=extra) (.inl (nameOld old portID v a)) < ordinal (.inl (nameOld old portID v b)) := by
  rcases a with e|p <;> rcases b with f|q
  · change (old.edge e.val).val < (old.edge f.val).val at h
    change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val <
      (finTwoEquiv.symm (decide (N.src f.val=v))).val+2*(old.edge f.val).val
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change (finTwoEquiv.symm (decide (N.src e.val=v))).val+2*(old.edge e.val).val < s.edges*2+(portID q.val).val
    have := (old.edge e.val).isLt
    have := (finTwoEquiv.symm (decide (N.src e.val=v))).isLt
    omega
  · change s.edges+(portID p.val).val < (old.edge f.val).val at h
    have := (old.edge f.val).isLt
    omega
  · change s.edges+(portID p.val).val < s.edges+(portID q.val).val at h
    change s.edges*2+(portID p.val).val < s.edges*2+(portID q.val).val
    omega

theorem order_facts (v : N.Site) :
    (ordered N old.edge portID v).Nodup ∧
      (ordered N old.edge portID v).Pairwise (fun a b => rowID N old.edge portID v a < rowID N old.edge portID v b) ∧
      ∀ a : Placement.Row N v, a ∈ ordered N old.edge portID v := by
  let _ := LinearOrder.lift' (rowID N old.edge portID v) (rowID N old.edge portID v).injective
  exact ⟨Finset.sort_nodup ..,(Finset.sortedLT_sort (Finset.univ : Finset (Placement.Row N v))).pairwise,fun a => (Finset.mem_sort _).mpr (Finset.mem_univ a)⟩

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Placement Subdivision
open OAI.Computability.BorderVNP.Packing.Inherited.Subdivision.Gates (order_facts increasing)
open scoped Classical

/-- Public index of a final tie: both endpoint slots of each cable precede all exterior ports. -/
def ordinal {m np : ℕ} : Gates.Old m np ≃ Fin (m*2+np) :=
  let side := (Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finProdFinEquiv
  (side.sumCongr (Equiv.refl (Fin np))).trans finSumFinEquiv

/-- Complete static rectangle for final cable-end and exterior ties. -/
def staticRows (m np : ℕ) : List (Gates.Old m np) := (List.finRange (m*2+np)).map ordinal.symm

variable {D np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {s : Shape} (old : Rows s N) (portID : P ↪ Fin np)

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkHistogram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing ParseBatchSort VPVNP.VerifierNetwork Word Shortening Epoch Cover
open PackedHistoryCircuit.Normalized

open scoped Classical

variable {S σ : Type*} [Fintype S] [Fintype σ] {count w : ℕ} (hist : Frame σ (S × Fin count × Fin w))

noncomputable def optional (z : S × Option (Fin count) × Fin w) : (S × Fin count × Fin w) ⊕ Unit :=
  match z.2.1 with
  | none => .inr ()
  | some i => .inl (z.1,i,z.2.2)

/-- Recover the matched total and every paid multiplicity from the shared
physical guess columns. The total needs only the width of the accepted word. -/
theorem exists_counts :
    ∃ f : Frame σ (S × Option (Fin count) × Fin w), f.size ≤ hist.size + 2 +
      Fintype.card S*(2*count+1)*(100*(w+1)^2) ∧
      ∀ x a, let h := fun i => value (fun j => hist.eval x (a,i,j))
        (∑ i, h i) < 2^w → ∀ i : Option (Fin count),
          value (fun j => f.eval x (a,i,j)) = i.elim (∑ t, h t) h := by
  let src := (parallelFrame hist OAI.Computability.BorderVNP.Packing.BankJoint.zero).select optional
  let expr := OAI.Computability.BorderVNP.Packing.totalExpr (List.finRange count)
  obtain ⟨sum,hs,hf⟩ := exists_words (Frame.initial (id : S × Option (Fin count) × Fin w → _)) id (fun _ => expr)
  let pick (z : S × Option (Fin count) × Fin w) : (S × Option (Fin count) × Fin w) ⊕ (S × Fin w) :=
    z.2.1.elim (.inr (z.1,z.2.2)) (fun _ => .inl z)
  let f := (sum.withInput.select pick).subst src
  have hsrc : src.size ≤ hist.size+1 := by
    simpa only [src,Frame.select_size,parallelFrame_size] using Nat.add_le_add_left (OAI.Computability.BorderVNP.Packing.BankJoint.zero_size (σ := σ)) hist.size
  have cost : sum.size ≤ 1 + Fintype.card S*(2*count+1)*(100*(w+1)^2) := by simpa [expr,OAI.Computability.BorderVNP.Packing.total_nodes] using hs
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    omega
  · intro x a h fit i
    cases i with
    | some i => simp [f,pick,src,optional,h]
    | none =>
      let env := fun i => value (fun j => src.eval x (a,i,j))
      have he (i : Fin count) : env (some i) = h i := by simp [env,h,src,optional]
      have hsum : ((List.finRange count).map (env ∘ some)).sum = ∑ t,h t := by
        rw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => he i
      have hg := hf (src.eval x) a
      simp only [Frame.initial_eval,id_eq] at hg
      have hh := hg (OAI.Computability.BorderVNP.Packing.total_fits env _ (hsum.trans_lt fit))
      simpa only [f,pick,Frame.subst_eval,Frame.select_eval,Option.elim_none,Frame.withInput_eval_inr]
        using hh.trans ((OAI.Computability.BorderVNP.Packing.total_value env _).trans hsum)

variable {D m k lev old : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I B P : Type} [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I old}
variable (s : Stage m B lev child) (room : ∀ a, s.matched a < 2^w) (q : s.Index e)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized
open Diagonal.ExternalSew.FieldExport ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B σ : Type} [Fintype A] [Fintype σ] (seed : A ↪ Fin n)


/-- Pin aliases and static port attachment fields of the common gate input.
The geometry front-end and its validity bit may have been produced jointly
with other retained block operands. -/
structure NodeFields (B σ : Type) where
  /-- Input pin for one bit of the program extent at a given child site row. -/
  child : Fin k × Fin V × Fin w → σ
  /-- Input pin for a bit of the guessed multiplicity of a summand at a given seed. -/
  guess : A × Fin e.count × Fin w → σ
  /-- Input pins carrying the saved directory, including cable endpoints and widths. -/
  saved : Inputs B (siteCapacity e (k*V) n) E w w → σ
  /-- Site row to which each occupied external port slot is attached. -/
  host : Fin np → ℕ
  /-- Bit width of each external port slot, with zero width for unused slots on a valid input. -/
  width : Fin np → ℕ
  siteFit : siteCapacity e (k*V) n ≤ 2^w

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

noncomputable abbrev childRows := Frame.initial (Sum.inl ∘ a.child : Fin k × Fin V × Fin w → σ ⊕ Bool)
noncomputable abbrev guesses := Frame.initial (Sum.inl ∘ a.guess : A × Fin e.count × Fin w → σ ⊕ Bool)
noncomputable abbrev counts := (exists_counts (guesses e a)).choose
noncomputable abbrev work := (exists_round e seed (parallelRows (childRows e a)) (counts e a)).choose
abbrev physical := TerminalCells.endpointFields a.siteFit a.saved a.host a.width
noncomputable abbrev words := (exists_directory (physical e a) (work e seed a)).choose

/-- Literal arithmetic side output for the common selected history node. -/
noncomputable def node : Frame σ (Fin (siteCapacity e (k*V) n) × Bool × Fin w) :=
  (words e seed a).subst (constants σ)

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {lev d : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}

variable (s : Stage m Bin lev child) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (q : s.Index e) (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seedID : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
    (n := n) (np := np) (w := w) e B σ)
variable (port : (Fin k × P) ↪ Fin np) (position : e.Entry → ℕ) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ)
variable (old : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)





end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkJoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening.StaticRows Shortening.PublicSegments
open PackedHistoryCircuit VPVNP.VerifierNetwork
open scoped Classical

variable {D m k V E n np w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]

/-- Previous geometry, both previous site widths and the current guessed profile. -/
abbrev WidthInput (Old A : Type) (k V count w : ℕ) :=
  (Fin k × (Old ⊕ (Fin V × Bool × Fin w))) ⊕ (A × Fin count × Fin w)

/-- Geometric result of the normalized saved node in its padded rectangles. -/
abbrev SavedPins (B : Type) (V E w : ℕ) := Fin E ⊕ Raw B V E w w

local notation3 (prettyPrint := false) "outV" => siteCapacity e (k*V) n
local notation3 (prettyPrint := false) "Pre" => WidthInput Old A k V e.count w
local notation3 (prettyPrint := false) "Geo" => SavedPins B outV E w

variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

/-- Read the extents from the child inputs, the actual guess from the current
node, and the endpoint fields from its newly emitted geometric directory. -/
def jointFields : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B
    (WidthInput Old A k V e.count w ⊕ (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit)) where
  child z := .inl (.inl (z.1,.inr (z.2.1,true,z.2.2)))
  guess z := .inl (.inr z)
  saved z := .inr (.inl (.inr (.inr z)))
  host := host
  width := width
  siteFit := fit

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

noncomputable abbrev shape : Frame Pre (Geo ⊕ Unit) := geom.subst (Frame.initial (Sum.map (fun z => (z.1,Sum.inl z.2)) id))

/-- The selected geometric circuit and its true width emitter, with one
common evaluation of the predecessor and newly saved endpoint pins. -/
noncomputable def jointNode : Frame (WidthInput Old A k V e.count w)
    ((SavedPins B (siteCapacity e (k*V) n) E w ⊕ (Fin (siteCapacity e (k*V) n) × Bool × Fin w)) ⊕ Unit) :=
  Retained.joint (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit))

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedGridShape
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Crossing Cover Epoch Packing Shortening.PublicCapacity Diagonal.ExternalSew

/-- At depth zero the schedule allocates exactly the site and cable rows of the grouped grid. -/
theorem gridShape_zero {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (gridDepth : ℕ) :
    SelectedSchedule.boundary S (gridDepth + 1) 0 =
      RowTrace.bottomShape (Fintype.card (_root_.OAI.Computability.BorderVNP.Epoch.Cube D)) gridDepth := by
  simp only [SelectedSchedule.boundary, epochRows, SelectedSchedule.bottom, RowTrace.bottomShape,
    CoverScale.sites, GridHosts.tileCount, Fintype.card_fun, Fintype.card_fin]

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkCompilationReturn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.Inherited.WorkWords
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "rootPins" => WithWidths (stagePins S.rounds) (V S.rounds) w

/-- The actual geometric post-frame with the two root width columns retained. -/
noncomputable def widthPost : Frame ((Fin (fan S) × child) ⊕ rootPins)
    (WithWidths (outer (t+1)) (shape (t+1)).sites w) := returnFrame A.post (congrArg Shape.sites endShape)

variable (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (number : e.Entry → ℕ) (q : A.epoch.F.Hist (A.epoch.run c).flat)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTerminalRoutingCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical

/-- All rows charged by the routing output compiler, including the padded
exterior intervals, original bundles and receiving group slots. -/
def routingRows (s : Shape) (cells original live : ℕ) : ℕ :=
  1+CellAddressCircuit.count s.sites (s.edges+4*live) live cells+original+live

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNodeProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open CellSparse Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open DirectoryCircuit InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m n s old np C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
variable {A : Type} [Fintype A] (seed : A ↪ Fin n)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
variable (carried : Frame σ (Pins R B d'))
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (counts : Frame σ (A × Option (Fin e.count) × Fin w))
variable (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
variable (successor : Fin (edgeCapacity e old n) → σ)

noncomputable def layer := (LayerRows.exists_successor_layer.{_,_,0} e oldF newF cut work extent occupied ports successor).choose
noncomputable def birth := (Birth.exists_mainSection e first seed newF counts hm).choose
noncomputable def hook := HookTape.asTape (InheritedHook.native e seed newF counts cut successor)

local notation3 (prettyPrint := false) "lf" => layer e oldF newF cut work extent occupied ports successor
local notation3 (prettyPrint := false) "bf" => birth e first hm seed newF counts
local notation3 (prettyPrint := false) "hf" => hook e seed newF cut counts successor

/-- The actual four-way chronological node frame, with the selected three physical
writers fixed before any represented input network or histogram is specified. -/
noncomputable def frame := nodeFrame carried lf bf hf

/-- The carried and the three newly emitted public row rectangles. -/
noncomputable def schema (old np w : ℕ) := nodeSchema S (LayerRows.schema old D np w) (Birth.schema e first A w)
  (HookTape.schema old D w)

variable (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
variable (perm : Fin D → Equiv.Perm A) (cuts : InheritedHook.ComputesCuts (m := m) pop code perm cut)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (positive : p.layout.Edge → Bool)
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (states : p.layout.Site → Site)
variable (prior payload : p.layout.Site → ℕ) (position : e.Entry → ℕ)

noncomputable abbrev packed := densePack p slot
noncomputable abbrev labels := CutCircuit.denseBin p.layout slot bin
noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm
noncomputable abbrev G := (output e (packed p slot) (labels p slot bin) perm (orient p slot positive) first q).layout
variable (cell : (G e first perm p slot bin positive q).Site → Fin C') (aux : (G e first perm p slot bin positive q).Site → ℕ)
local notation3 (prettyPrint := false) "p₀" => packed p slot
local notation3 (prettyPrint := false) "bin₀" => labels p slot bin
local notation3 (prettyPrint := false) "or₀" => orient p slot positive
local notation3 (prettyPrint := false) "oldID" => CutCircuit.denseRows p.layout slot

local notation3 (prettyPrint := false) "eID" => outputRows e p₀ bin₀ perm or₀ first q oldID seed


local notation3 (prettyPrint := false) "pieces" name => (fun v => Layer.orderedCuts p₀ oldID portID v e bin₀ perm name or₀ first q eID)

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeTimedModes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator TeamScales Filter Diagonal.Layout
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- True native value of the installed startup and evaluator, on the original
header determined by the processor input and the external wire assignment. -/
noncomputable def packetNative (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  let a := args u
  let F := G.processorFields u pin ext a.ibase a.hbase a.starbase
  nativeValue (processorMachine (withStartup eval) (pub u) mac (reg u) F) ticks burst clock

/-- Only the positive branch tag contributes to the evaluator term. Its signed
integer counts the same native program with the same original charged cutoff. -/
noncomputable def positiveMaskedNativeValue (G : Wiring R r t d link inner n Edge) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (ticks burst clock : ℕ) (ext : Exterior R r link → Bool) (u : Fin (R+1)) : ℤ :=
  if modeTag (w:=w) G args pin ext u=0 then 0 else packetNative G eval mac pub reg args pin ticks burst clock ext u

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalTieFrozen
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical Shortening.PublicCapacity
open FrozenTape Subdivision VPVNP.VerifierNetwork ParseBatchSort
open scoped Classical

variable {s : Shape} {np C d k w : ℕ} {σ : Type*} [Fintype σ]
variable (F : CellAddressCircuit.Fields s.sites s.edges np C d k w σ) (work : Fin s.sites → Fin w → σ)
variable (occupied : Fin s.edges → σ) (portUsed : Fin np → Bool) (one : 1 < 2^w)

/-- The same stable rectangular row order used in the final native geometry template. -/
def tieSchema (m np w : ℕ) := NineWords.schema (staticRows m np) w

/-- The uniform numeric emitter of absolute binding records. -/
noncomputable def numeric :=
  Classical.choose (Layer.emit d w (inputs F work occupied portUsed))



variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (rows : Rows s N) (ports : P ↪ Fin np) (cell : N.Site → Fin C) (state : N.Site → Site)
variable {x : σ → Bool} (rep : Represents N cell (fun u => (state u).size) rows.site rows.edge ports F x)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun u => (state u).size)+suppliedSize N cell c < 2^w)
variable (size : ∀ v, (state v).incoming = incoming N v)
variable (hw : ∀ v, value (x ∘ work (rows.site v)) = (state v).work)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (live : ∀ i, portUsed i = true ↔ i ∈ Set.range ports)


end Packing.Inherited.FinalTies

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

/-- The fixed emitted Boolean program is chosen before any network instance,
routing data, or private state. -/
noncomputable def frozen : Frame σ (Row s.edges np extra × Layer.Output d' w) :=
  Classical.choose (emit_subdivision oldF newF work extent present)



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

/-- Public scalar and row order of the complete subdivision rectangle. -/
def tapeSchema (m np extra w : ℕ) :
    Schema (Row m np extra) (Row m np extra × Fin 9 × Fin w) :=
  NineWords.schema ((List.finRange ((m*2+np)+m*extra)).map ordinal.symm) w

/-- The actual fixed circuit wired into a frozen tape for this stage. -/
noncomputable def tapeFrame :
    Frame σ (FrozenTape.Pins (Row s.edges np extra) (Row s.edges np extra × Fin 9 × Fin w) d') :=
  NineWords.adapt (frozen oldF newF work extent present)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSubdivisionImage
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

local notation3 (prettyPrint := false) "rows" => old.subdivide route extra fit
variable {x : σ → Bool}


variable (prior : Site.Programs N)
variable (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site
  (old.subdivide route extra fit).edge portID x)
variable (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming (N.subdivide route) v < 2^w)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
variable (hw : ∀ v, value (x ∘ work (old.site v)) = (prior v).program.work)
variable (he : ∀ v, value (x ∘ extent (old.site v)) = (prior v).program.size)

open FrozenTape
variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (previous : Frame σ (FrozenTape.Pins R B d))

/-- Actual successor codebook on the reserved prefix of original site rows. -/
noncomputable def retainedCodes : Fin s.sites ↪ Fin (2^d') := (Fin.castAddEmb (extra*s.edges)).trans newF.sites

/-- Translate old frozen owner keys to the true retained addresses and append new sparse words. -/
noncomputable def completeTape :=
  appendFrame ((FrozenTape.rekey oldF.sites (retainedCodes newF)).subst previous)
    (tapeFrame oldF newF work extent present)

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFinalReportSpare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports.Spare

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
  VPVNP.VerifierNetwork CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
  Inherited Inherited.FrozenTape CellSparse.Packet DiagonalTallyCellReports
open Diagonal.ExternalSew.FieldExport (constants constants_eval constants_size)

open scoped Classical

/-- Shared report pins, the spare's literal zero, and the independent public
fields used elsewhere by the chronological packet emitter. -/
abbrev Field (C g digits : ℕ) (E : Type) := Option (Pin C g digits) ⊕ E

variable {a s m n C g digits w : ℕ} {E I Orig : Type}

/-- Source of the true private-wire word for each owner of the history table. -/
def priv : Fin (C+1) → Field C g digits E :=
  Fin.lastCases (.inl none) (fun c => .inl (some (.inl c)))

/-- Real rows have the complete gadget-major field list. The skipped owner
has an empty report list, including when there are no real cells. -/
def reports : Fin (C+1) → List (List (Field C g digits E)) :=
  Fin.lastCases [] (fun c => (countPins c).map (List.map (fun p => .inl (some p))))

/-- Select a report wire, the shared literal-zero wire, or an independent
public operand at its original bit position. -/
def fieldPin {σ : Type*} (live : (Pin C g digits ⊕ E) × Fin w → σ) (zero : σ) :
    Field C g digits E × Fin w → σ
  | (.inl none,_) => zero
  | (.inl (some p),j) => live (.inl p,j)
  | (.inr p,j) => live (.inr p,j)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Actual word frame for all real cells, plus the single constant wire
used for every bit of the skipped cell's private size. -/
noncomputable def fields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ (Field C g digits E × Fin w) :=
  ((constants _).subst (joinFields base rest)).select (fieldPin Sum.inl (.inr false))

variable {cap d t : ℕ} {R B U V : Type} (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

variable {D d₀ k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)
  (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d₀ k w σ) (z : σ → Bool) (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F z)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c (fun v => (state v).size) + suppliedSize N cell c < 2^w)
  (rest : Frame σ (E × Fin w))


end Packing.FinalReports.Spare

namespace CellPacketGeometry.History.Native

open Packing.FinalReports

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistorySeedWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch Packing Shortening PublicCapacity Diagonal Diagonal.ExternalSew
open TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

local notation "axes" => Fintype.card (Cube D)
local notation "degree" => Fintype.card (DeckGrid.Direction axes)

/-- The actual per-tile initial record budget, including the one-copy
factor table, repeated evaluation slab and every private delivery. -/
noncomputable def initialMass (n r d copies headerFactor : ℕ) : ℕ :=
  let cap := DeckGrid.seedBoxCapacity n r axes d degree
  let dB := DeckGrid.seedDescriptionWidth n r axes d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
  DeckGrid.baseMass degree cap (DeckGrid.seedChannelWidth n r axes d) copies dB

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenFormats
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening Shortening.PublicCapacity

/-- Static finite row and scalar-bit types together with their physical ordering and tags. -/
structure Format where
  /-- One named slot for each candidate public record. -/
  Rows : Type
  /-- The public scalar bits retained by the frame. -/
  Payload : Type
  /-- Enumeration of all reserved row slots. -/
  [rowsFinite : Fintype Rows]
  /-- Enumeration of all physical scalar pins. -/
  [payloadFinite : Fintype Payload]
  /-- Fixed record order, relocation tags, widths and payload coordinates. -/
  schema : Schema Rows Payload

attribute [instance] Format.rowsFinite Format.payloadFinite

namespace Format

/-- Package an already checked physical schema without changing its row or field types. -/
def ofSchema {R B : Type} [Fintype R] [Fintype B] (s : Schema R B) : Format := ⟨R,B,s⟩

/-- The public bottom tape, with actual birth records and any reserved empty slots. -/
noncomputable def bottom {V : Type} [Fintype V] (rows : V → List CellSparse.Record) (holes w : ℕ) : Format :=
  ofSchema (Bottom.schema rows holes w)

/-- A disjoint copy of every prior slot in each physical child rectangle. -/
def parallel (S : Format) (k : ℕ) : Format := ofSchema (S.schema.parallel k)

/-- Concatenate two chronological blocks using the real source-word tags. -/
def append (S T : Format) : Format := ofSchema (S.schema.append T.schema)

/-- The original endpoint and inserted relay rectangle at an outer boundary. -/
def subdivision (old np extra w : ℕ) : Format := ofSchema (Subdivision.Gates.tapeSchema old np extra w)

/-- The actual joined child tapes followed by retained intervals, new birth rows and terminal hooks.
The old edge capacity and port capacity are those of the joined network. -/
noncomputable def round {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (A : Type)
    [Fintype A] (k old np w : ℕ) (prior : Format) : Format :=
  ofSchema (Node.schema e (0,false) (A := A) (prior.schema.parallel k) old np w)

/-- State pins after saving the named geometry, both work-width words and the cumulative tape. -/
abbrev Output (S : Format) (geometry : Type) (sites w d : ℕ) :=
  (geometry ⊕ (Fin sites × Bool × Fin w)) ⊕ Pins S.Rows S.Payload d

end Format

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenProgramSchemas
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

/-- The actual public seed type of the stage that writes the new intrinsic rows. -/
noncomputable abbrev Seeds (i : Fin b) :=
  PublicDenseReceipt.Seed (path.pattern i).bins (path.asPath.depth last high (i.val+1))

/-- One active selected node, with the exact public joined edge and port capacities. -/
noncomputable def innerRound (i : Fin b) (prior : Format) : Format :=
  Format.round e (Seeds path last high i) k (k*E i.val) (Parallel.nestedCapacity k np (i.val+1)) w prior

/-- The installed frozen format at each level of this finite path. An index past its end
refers to the terminal format, so only the path's actual stages introduce fresh rows. -/
noncomputable def inner (base : Format) : ℕ → Format
  | 0 => base
  | j+1 => let prior := inner base j
           if hj : j < b then innerRound path last high k E np w ⟨j,hj⟩ prior else prior

/-- The source state includes exactly its existing chronology before the first node. -/
@[simp] theorem inner_zero (base : Format) : inner path last high k E np w base 0 = base := rfl

/-- At every attained physical stage, the next format is its four-way public node schema. -/
theorem inner_next (base : Format) (i : Fin b) :
    inner path last high k E np w base (i.val+1) =
      innerRound path last high k E np w i (inner path last high k E np w base i.val) := by
  rw [inner,dite_eq_left i.isLt]

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {D m k V V' E n np w : ℕ} [NeZero D] {K : Type} [Field K]
variable (e : PaidIdentity K D m) {A B Old : Type} [Fintype A] [Fintype B] [Fintype Old]
variable (seed : A ↪ Fin n) (p : Ports np) (eq : V' = siteCapacity e (k*V) n) (fit : V' ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))

/-- Compile the literal selected stage on its prescribed source-path
rectangle, retaining both site-width words in its output. -/
noncomputable def jointAt : Frame (WidthInput Old A k V e.count w) (WithWidths (SavedPins B V' E w) V' w ⊕ Unit) := by
  subst V'
  exact jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (p.parallel k V).host (p.parallel k V).width fit geom

variable {d lev : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (s : Stage m Bin lev child) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V) (pdir : Directory (s.result e q) V' E)

variable (code : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)


variable (kernel : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)





end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrepFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords.Prep

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit Diagonal.ExternalSew.FieldExport VPVNP.VerifierNetwork
open CellAddressCircuit CellAddressViews
open scoped Classical

variable {s : Shape} {V E w n : ℕ} (extra : ℕ) (hv : V = (s.subdivide extra).sites)
variable {σ B : Type} [Fintype σ]
variable (previous : Fin s.sites × Fin w → σ) (endpoint : Inputs B V E w w → σ)
variable (p : Ports n) (fit : V ≤ 2^w)

/-- Alias each original full extent, and introduce the shared zero for the inserted and
reserved sites. Transport the result to the stage's scheduled site rectangle. -/
noncomputable def workTable : Frame (σ ⊕ Bool) (Fin V × Fin w) :=
  (subdivision extra (Frame.initial (Sum.inl ∘ previous))).select fun z => (Fin.cast hv z.1,z.2)

abbrev fields := TerminalCells.endpointFields fit endpoint p.host p.width

/-- One physical child's work and full extent. The width adder takes its incidence
area from the actual newly subdivided endpoint directory. -/
noncomputable def cell : Frame σ (Fin V × Bool × Fin w) :=
  (exists_directory (fields endpoint p fit) (workTable extra hv previous)).choose.subst (constants σ)

/-- Complete row cost, including the virtual endpoint sort and the row additions. -/
noncomputable def charge (V E n w : ℕ) :=
  6 + gateBound V E n V w w w + labelBound V E n w w +
    Fintype.card (View V E n V)*w*(60*w+16) + V*3*(100*(w+1)^2)

variable {D : ℕ} {Q : Type} [Fintype Q] {bits : Q → ℕ} (N : Network D Q bits)
variable (sites : N.Site ↪ Fin V) (edges : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (ports : Q ↪ Fin n)
variable (x : σ → Bool) (programs : Site.Programs N)

variable {k : ℕ} {Old : Type} [Fintype Old] [Fintype B]
local notation3 (prettyPrint := false) "old" => WithWidths Old s.sites w
local notation3 (prettyPrint := false) "geo" => SavedPins B V E w
local notation3 (prettyPrint := false) "allPins" => (Fin k × old) ⊕ (Fin k × geo)

variable (g : Frame (Fin k × Old) (Fin k × SavedPins B V E w))

/-- Read only the old extent of this child. Its geometric inputs are handled by the
common pass over the whole tuple. -/
def prevPin (i : Fin k) (z : Fin s.sites × Fin w) : allPins :=
  .inl (i,.inr (z.1,true,z.2))

/-- Newly computed cable pointer/width fields, selected from this child's geometric rows. -/
def endPin (i : Fin k) (z : Inputs B V E w w) : allPins := .inr (i,.inr (.inr z))

noncomputable abbrev shapePass : Frame (Fin k × old) (Fin k × geo) :=
  g.subst (Frame.initial fun z => (z.1,.inl z.2))

noncomputable abbrev children := fun i : Fin k => cell extra hv
  (prevPin (Old := Old) (B := B) (V := V) (E := E) i)
  (endPin (s := s) (Old := Old) i) p fit

/-- Evaluate the geometric subdivision just once, then compute both widths independently
on the endpoint table of each physical child. -/
noncomputable def batch : Frame (Fin k × WithWidths Old s.sites w)
    (Fin k × WithWidths (SavedPins B V E w) V w) :=
  let f := (exists_parallelFrames (children (Old := Old) (B := B) (E := E) (k := k) extra hv p fit)).choose
  (f.withInput.select (fun z => match z.2 with
    | .inl j => .inl (.inr (z.1,j))
    | .inr a => .inr ⟨z.1,a⟩)).subst (shapePass g).withInput

variable (x' : Fin k × WithWidths Old s.sites w → Bool)

end Packing.Inherited.WorkWords.Prep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenPrepBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.PrepBatch

open Crossing Shortening Shortening.PublicCapacity Shortening.PublicEndpoints
open PackedHistoryCircuit WorkWords Subdivision Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork ParseBatchSort

variable {k w np extra : ℕ} {s : Shape} (T : Format)
    {Old A B : Type} [Fintype Old] [Fintype B]
local notation3 (prettyPrint := false) "newS" => (s.subdivide extra).sites
local notation3 (prettyPrint := false) "newE" => (s.subdivide extra).edges
local notation3 (prettyPrint := false) "X" => Fin k × T.Output Old s.sites w w
local notation3 (prettyPrint := false) "Y" => WithWidths (SavedPins B newS newE w) newS w
local notation3 (prettyPrint := false) "J" => (Fin k × T.Output Old s.sites w w) ⊕ (Fin k × WithWidths (SavedPins B newS newE w) newS w)
variable (prior : Inputs A s.sites s.edges w w → Old) (ports : WorkWords.Ports np) (fit : (s.subdivide extra).sites ≤ 2^w)

def oldRead (i : Fin k) (a : Inputs A s.sites s.edges w w) : J := .inl (i,.inl (.inl (prior a)))
def newRead (i : Fin k) (a : Inputs B newS newE w w) : J := .inr (i,.inl (.inr (.inr a)))

/-- Old site/cable endpoints in this child's own physical source. -/
def oldFields (i : Fin k) : CellAddressCircuit.Fields s.sites s.edges np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields ((Nat.le_add_right s.sites _).trans fit)
  (oldRead (extra := extra) (B := B) T prior i) ports.host ports.width

/-- The new hop and port directory read from this child's width-bearing geometry result. -/
def newFields (i : Fin k) : CellAddressCircuit.Fields newS newE np 1 w 0 w (J ⊕ Bool) := TerminalCells.endpointFields fit
  (newRead (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T i) ports.host ports.width

/-- Both old per-site numerical fields, before updating the work and complete extent. -/
def siteWord (i : Fin k) (b : Bool) (r : Fin s.sites) (j : Fin w) : J ⊕ Bool :=
  .inl (.inl (i,.inl (.inr (r,b,j))))

/-- An actual successor hop's occupancy in the computed child directory. -/
def hopPresent (i : Fin k) (r : Fin newE) : J ⊕ Bool := .inl (.inr (i,.inl (.inl r)))

/-- The previous chronology at one physical child, forwarded directly from its source slots. -/
noncomputable def earlier (i : Fin k) : Frame (J ⊕ Bool) (Pins T.Rows T.Payload w) :=
  Frame.initial fun r => .inl (.inl (i,.inr r))

local notation3 (prettyPrint := false) "F0" => oldFields (B := B) T prior ports fit
local notation3 (prettyPrint := false) "F1" => newFields (B := B) (Old := Old) T ports fit
local notation3 (prettyPrint := false) "words" => siteWord (B := B) (Old := Old) (extra := extra) T
local notation3 (prettyPrint := false) "present" => hopPresent (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 (prettyPrint := false) "initial" => earlier (B := B) (Old := Old) (s := s) (extra := extra) (w := w) T
local notation3 (prettyPrint := false) "Out" => T.append (Format.subdivision s.edges np extra w)

/-- All frozen records at one child in their actual chronological order. -/
noncomputable def leaf (i : Fin k) : Frame (J ⊕ Bool) (Pins (Out).Rows (Out).Payload w) :=
  Gates.completeTape (F0 i) (F1 i) (words i false) (words i true) (present i) (initial i)

/-- Raw budget of this genuine copy's whole record tape, including all earlier owner queries. -/
noncomputable def leafCharge (i : Fin k) : ℕ :=
  lookupCost s.sites (Fintype.card T.Rows) w w +
    ((Gates.inputs (F0 i) (F1 i) (words i false) (words i true) (present i)).size+1+
      Fintype.card (Gates.Row s.edges np extra)*(4500*(w+1)^2))

variable (pre : Frame (Fin k × WithWidths Old s.sites w) (Fin k × WithWidths (SavedPins B (s.subdivide extra).sites (s.subdivide extra).edges w) (s.subdivide extra).sites w))

/-- Shared raw pins and computed endpoint fields, with one pair of constants for all children. -/
noncomputable def joint : Frame X (J ⊕ Bool) :=
  (constants J).subst ((pre.subst (Frame.initial fun z : Fin k × WithWidths Old s.sites w => ((z.1,Sum.inl z.2) : X))).withInput)

noncomputable def copies := (exists_parallelFrames (leaf (k := k) (B := B) T prior ports fit)).choose

/-- One width-bearing geometry pass followed by all real children, with the calculated new
geometry and complete tape joined by output wiring. -/
noncomputable def batch : Frame X (Fin k × (Y ⊕ Pins (Out).Rows (Out).Payload w)) :=
  let f := copies (k := k) (B := B) T prior ports fit
  (f.withInput.select (fun z => match z.2 with
    | .inl g => .inl (.inl (.inr (z.1,g)))
    | .inr r => .inr ⟨z.1,r⟩)).subst (joint T pre)

variable (x : Fin k × T.Output Old s.sites w w → Bool)

end Packing.Inherited.FrozenTape.PrepBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenCarryCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicCapacity Diagonal Filter TeamScales
open PackedHistoryCircuit PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP.VerifierNetwork
open CellPacketGeometry.LiveWords

open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : Normalized.SiteSchedule e)

/-- Fresh frozen endpoint/relay rows allocated at an epoch's input. -/
noncomputable def subdividedSlots (start t : ℕ) :=
  let s := epochRows e S.fanIn S.rounds (interiors S) (seedCount S start) (bottom (D := D) start) t
  Fintype.card (Subdivision.Gates.Row s.edges (portSlots S start t 0) (interiors S))

/-- The fixed combining block includes all retained interval candidates,
paid seed templates and terminal hooks before the geometry guard is applied. -/
noncomputable def freshSlots (start t j : ℕ) :=
  let old := (before S start t j).parallel S.fanIn
  Fintype.card (RoundRows e (0,false) (Fin (seedCount S start t j)) old.edges (portSlots S start t (j+1)))

/-- Actual number of reserved earlier record rows in one child of a public combining node. -/
noncomputable def priorSlots (start base t j : ℕ) :=
  let subdiv := subdividedSlots S start
  let fresh := freshSlots S start
  let outer := epochSlots S.fanIn S.rounds subdiv fresh base t
  combineSlots S.fanIn (fresh t) (outer+subdiv t) j

/-- The Batcher owner-key pass costs a cubic logarithmic factor per physical
input or lookup request, for arbitrary payload bits kept in the same frame. -/
theorem lookupCost_cubic (slots queries d d' W : ℕ) (hb : Nat.clog 2 (slots+queries) ≤ W)
    (hd : d ≤ W) (hd' : d' ≤ W) :
    lookupCost slots queries d d' ≤ 1000*(slots+queries+1)*(W+1)^3 := by
  change histogramBudget slots queries d d' ≤ _
  apply (histogram_cubic hb hd hd').trans
  exact (Nat.mul_le_mul_right _ (pow_clog_le (slots+queries))).trans_eq (by ring)

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSelectedSchemas
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicCapacity Cover Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : Normalized.SiteSchedule e) (start w : ℕ)

/-- Full old endpoint/relay block installed separately for each child at the start of an epoch. -/
noncomputable def installed (t : ℕ) (prior : Format) : Format :=
  prior.append (Format.subdivision (boundaryShape S start t).edges (portSlots S start t 0) (interiors S) w)

/-- The public template for this epoch, beginning with one already subdivided child. -/
noncomputable def pathFrom (t : ℕ) (prior : Format) (j : ℕ) : Format :=
  inner S.source S.last (S.high (EnrichedOuter.offset S start t)) S.fanIn (fun i => (before S start t i).edges)
    (portSlots S start t 0) w (installed S start w t prior) j

/-- The cumulative format at each actual outer boundary. The root of the complete inner tree
is also the source tape of the flattened outer return. -/
noncomputable def epoch (base : Format) : ℕ → Format
  | 0 => base
  | t+1 => pathFrom S start w t (epoch base t) S.rounds

/-- Actual inner state format of an epoch entered with the full saved previous history. -/
noncomputable def stage (base : Format) (t j : ℕ) : Format :=
  pathFrom S start w t (epoch S start w base t) j

/-- The original bottom frame supplies exactly this initial format. -/
@[simp] theorem epoch_zero (base : Format) : epoch S start w base 0 = base := rfl

/-- Complete raw public output at a saved outer site/cable boundary. -/
noncomputable abbrev outerPins (base : Format) (t : ℕ) :=
  (epoch S start w base t).Output (EnrichedOuter.Boundary.Pins S start (boundaryShape S start) w t)
    (boundaryShape S start t).sites w w

/-- Complete named inner output, including the two measured per-site widths and all retained records. -/
noncomputable abbrev stagePins (base : Format) (t j : ℕ) :=
  (stage S start w base t j).Output
    (S.source.StatePins S.last (S.high (EnrichedOuter.offset S start t))
      (fun i => (before S start t i).sites) (fun i => (before S start t i).edges) w j)
    (before S start t j).sites w w

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPrep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.PhysicalEpochs Packing.Inherited Packing.Inherited.WorkWords Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation "stagePins" => S.source.StatePins S.last (S.high (offset S start t)) V E w
local notation "outer" => Pins S start shape w
local notation "child" => WithWidths (outer t) (Shape.sites (shape t)) w
local notation "leafPins" => WithWidths (stagePins 0) (V 0) w
local notation3 (prettyPrint := false) "leafData" => Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (S.level (offset S start t) 0+1) ⊕ ↥(S.source.catalog 0)

variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) {n : ℕ} (p : WorkWords.Ports n) (fit : V 0 ≤ 2^w)

/-- The true batched subdivision, with the inherited work and its updated extent at each
scheduled site. The two static port arrays are shared by all children. -/
noncomputable def widthPre : Frame (Fin (fan S) × child) (Fin (fan S) × leafPins) :=
  Prep.batch (s := shape t) (V := V 0) (E := E 0) (w := w) (k := fan S) (Old := outer t)
    (B := leafData) ⌈S.budget/S.radius⌉₊ hv p fit A.pre

variable (y : Fin (fan S) → WithWidths (Pins S start shape w t) (shape t).sites w → Bool)

variable (rows : A.epoch.F.SiteRows)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (port : WorkWords.Ports (rows.nPort 0))


end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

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

abbrev fields := TerminalCells.endpointFields fits read ports.host ports.width
noncomputable abbrev work := (exists_extent (fields read ports fits)
  (bottomPad occupied w (copies*(fine+report)))).choose
noncomputable abbrev widths := (exists_directory (fields read ports fits)
  (work read ports fits occupied copies fine report)).choose

/-- Run the shared geometric seed once, compute the private work slab, and add the current
incidences to obtain the full extent. The original geometric pins are retained in the output. -/
noncomputable def frame : Frame σ (WithWidths Geo V w) :=
  (((widths read ports fits occupied copies fine report).subst (constants Geo)).withInput).subst geom

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin V) (edge : N.Edge ↪ Fin E) (dummy : Fin E → N.Site) (port : P ↪ Fin n)
    (boxes : N.Site → List CellSparse.Factor)
local notation3 (prettyPrint := false) "birth" v => bornWith N edge port v copies fine (bottomStride (fine+incoming N v) report) (boxes v)

end Packing.Inherited.WorkWords.BottomPrep

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenLayerCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit CellAddressViews
open PackedHistogram VPVNP.VerifierNetwork

variable {s old np C d k w R W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s old np C d k w σ)

theorem addressBound_cubic (rows : 1+CellAddressCircuit.count s old np C ≤ R)
    (widths : d ≤ W ∧ k ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    2+gateBound s old np C d k w+labelBound s old np d k+Fintype.card (View s old np C)*w*(60*k+16) ≤
      3200*R*(W+1)^3 := by
  obtain ⟨hd,hk,hw,hl⟩ := widths
  let unit := R*(W+1)^3
  have ar : 1+((old+C)+(s+C))+(((old+old)+np)+C) ≤ R := by simpa [CellAddressCircuit.count,Nat.add_assoc] using rows
  have hr : 0 < R := by omega
  have hu : 0 < unit := Nat.mul_pos hr (by positivity)
  have logBound (x : ℕ) (hx : x ≤ R) := (Nat.clog_mono_right 2 hx).trans hl
  have label : labelBound s old np d k ≤ 1000*unit := by
    change lookupCost s (old+old+np) d k ≤ _
    apply (lookupCost_cubic _ _ _ _ W (logBound _ (by omega)) hd hk).trans
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 (by omega : s+(old+old+np)+1 ≤ R))).trans_eq (by ring)
  have cap : CellAddressCircuit.count s old np C ≤ R := by omega
  have part := Nat.mul_le_mul (OAI.Computability.BorderVNP.Packing.RoutingOutputs.padded cap hr) (OAI.Computability.BorderVNP.Packing.RoutingOutputs.sort_poly hk hw (logBound _ cap))
  rw [show 2*R*(500*(W+1)^3) = 1000*unit by dsimp [unit]; ring] at part
  have gate : gateBound s old np C d k w ≤ 2001*unit := by dsimp only [gateBound]; omega
  have per : w*(60*k+16) ≤ 100*(W+1)^3 := by
    calc _ ≤ W*(60*W+16) := by gcongr
         _ ≤ _ := by nlinarith only [Nat.zero_le (W^3),Nat.zero_le (W^2),Nat.zero_le W]
  have tail := Nat.mul_le_mul (show old+old+np+(s+3*C) ≤ R by omega) per
  rw [show R*(100*(W+1)^3) = 100*unit by dsimp [unit]; ring] at tail
  simp only [View,End,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.mul_assoc (old+old+np+(s+3*C)),Nat.mul_assoc 3200 R]
  omega

theorem view_cubic (rows : 1+CellAddressCircuit.count s old np s ≤ R) (widths : d ≤ W ∧ w ≤ W ∧ Nat.clog 2 R ≤ W) :
    (Views.frame F).size ≤ 3200*R*(W+1)^3 :=
  (Views.frame_size F).trans (addressBound_cubic rows ⟨widths.1,widths.1,widths.2⟩)

variable {D m seeds C' d' k' : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (work extent : Fin s → Fin w → σ)




end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenFreshCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Node

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals CellAddressCircuit
open InheritedProfile BankJoint VPVNP.VerifierNetwork PackedDeckScore
open OAI.Computability.BorderVNP.Packing.Inherited.FrozenTape.LayerRows (view_cubic)

open scoped Classical

variable {D m s old np n C C' d d' k k' w W : ℕ} [NeZero D] {K : Type*} [Field K]
  (e : PaidIdentity K D m) (first : Fin D × Bool) (hm : 0 < m)
  {A : Type} [Fintype A] (seed : A ↪ Fin n)
  {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (carried : Frame σ (Pins R B d'))
  (F : Fields s old np C d k w σ) (newF : Fields (siteCapacity e s n) (edgeCapacity e old n) np C' d' k' w σ)
  (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (counts : Frame σ (A × Option (Fin e.count) × Fin w))
  (work extent : Fin s → Fin w → σ) (occupied : Fin old → σ) (ports : Fin np → Bool)
  (successor : Fin (edgeCapacity e old n) → σ)





local notation3 (prettyPrint := false) "ops" => adjustNodes e + BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first

omit [NeZero D] in
/-- The fixed coefficient of the fresh gate cost, independent of the
geometric arrays and the supplied histogram. -/
noncomputable def freshCoefficient := 400000+mainRows e first+100*(ops+InheritedHook.nodes e)

end Packing.Inherited.FrozenTape.Node

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenSchemaMeasures
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Shortening CellPacketGeometry.History

variable {R B R' B' : Type}

/-- Four finite source costs needed by the routing geometry and packet compiler. -/
inductive Measure where
  /-- The entire type of possible record slots. -/
  | slots
  /-- Number of entries traversed by the public physical roster. -/
  | rows
  /-- Number of scalar positions represented by that roster's relocation tags. -/
  | words
  /-- The entire type of immutable scalar-bit pins. -/
  | payload

/-- Read the cost of the actual named physical format. -/
def Measure.count : Measure → Format → ℕ
  | .slots,S => Fintype.card S.Rows
  | .rows,S => S.schema.rows.length
  | .words,S => tagWords S.schema
  | .payload,S => Fintype.card S.Payload

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The three actual fresh block types introduced by one combining node. -/
noncomputable def freshFormat (A : Type) [Fintype A] (old np w : ℕ) : Format :=
  Format.ofSchema ((LayerRows.schema old D np w).append
    ((Birth.schema e (0,false) A w).append (HookTape.schema old D w)))

end Packing.Inherited.FrozenTape

namespace Packing.Inherited.FrozenTape.ProgramSchemas

open Crossing Shortening Shortening.PublicDenseReceipt PackedHistoryCircuit.Normalized

variable {D m b : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {h H ν : ℝ}
    (path : SourcePath b e h H ν) (last high k : ℕ) (E : ℕ → ℕ) (np w : ℕ)

end Packing.Inherited.FrozenTape.ProgramSchemas

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNodeRectangle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Packing Shortening PublicCapacity TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The site and cable arrays, supplied port arguments, and birth histogram slots charged
by one selected width computation. -/
noncomputable def widthScanRows (start t j ports : ℕ) : ℕ :=
  let next := before S start t (j+1)
  1 + CellAddressCircuit.count next.sites next.edges ports next.sites + seedCount S start t j

/-- The fixed sewing template determines the overhead per row of the joined input. -/
noncomputable def widthScanFactor := 4*sewFactor e (bins S)+bins S+2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankHookWordRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.Inherited Packing.InheritedBank Packing.CoverScale
open Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The explicit physical hook address bound at every selected shortening node. -/
def Compiled.HookRoom (S : SiteSchedule e) (T w B : ℕ) : Prop :=
  ∀ t < T, ∀ i : Fin S.rounds,
    let b := widthBudget S (S.publicProgramFactor^t*B) i.val
    HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*b)
      ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
        ((S.source.pattern i).record*S.fanIn*b)) < 2^w

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedHistoryBoxRoster
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited PublicCapacity EnrichedOuter CellSparse Diagonal.ExternalSew
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (start : ℕ) (number : e.Entry → ℕ)
    (initialRoster : Fin (boundaryShape S start 0).sites → List (List Factor))

/-- Fixed table bodies on the full outer site rectangle, including every unused slot. -/
noncomputable def historyRoster : (t : ℕ) → Fin (boundaryShape S start t).sites → List (List Factor)
  | 0 => initialRoster
  | t+1 => BoxRoster.steps (b := S.rounds) (k := S.fanIn) (V := fun j => (before S start t j).sites)
      e number (fun i => seedCount S start t i.val) (fun _ => rfl)
      (BoxRoster.subdivided (s := boundaryShape S start t) (interiors S)
        (historyRoster t)) S.rounds

variable {S start} {P : Type} [Fintype P] {bits : P → ℕ} {T w : ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedFrozenNamedCarry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open VPVNP.VerifierNetwork
open scoped Classical

variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] {k s d w : ℕ}
    (oldRoom : s ≤ 2^d) (newRoom : k*s ≤ 2^w) (childPin : Fin k × Pins R B d → σ)

/-- Public gate sequence for rekeying and preserving all child tapes in one
common input array. The aliasing step has no Boolean gates. -/
noncomputable def carryFrame : Frame σ (Pins (Fin k × R) (Fin k × B) w) :=
  parallelFramePins ((exists_carry (Row := R) (Payload := B) (Fin.castLEEmb oldRoom)
    (Fin.castLEEmb newRoom)).choose.subst (Frame.initial childPin))

end Packing.Inherited.FrozenTape

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.StaticRows
open Epoch Epoch.Round Shortening.CombiningStep Packing Packing.Inherited Inherited.FrozenTape
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000

variable {D m b k last high w d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e)
    {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : Schema R B)
    (oldRoom : V i.val ≤ 2^d)
    (physicalFit : siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed
      (path.pattern i).bins (path.asPath.depth last high (i.val+1)))) ≤ 2^w)
    (childPin : Fin k × Pins R B d → σ) (x : σ → Bool)
    (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)





end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end



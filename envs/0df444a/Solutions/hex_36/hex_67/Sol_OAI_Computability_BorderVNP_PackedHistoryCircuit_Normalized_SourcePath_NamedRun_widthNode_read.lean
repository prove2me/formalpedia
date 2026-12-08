-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.widthNode_read
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:13:22.117613+00:00
-- url     : https://prove2.me/submissions/f2904013-5316-40be-a698-2ee4cdc4040f

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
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
-- OAI.Computability.BorderVNP.ShortenStaticRowsAccess
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable {nSites nEdges nSeeds : ℕ}
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges)
variable (seed : A ↪ Fin nSeeds)

variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- The public endpoint row gives the exact attachment sites and width of its sewn hook.
In particular no inverse search over the selected cables is needed at a terminal. -/
theorem hook_fields (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    let L := (output e p bin perm positive first q).layout
    let z := seedHook e p bin perm a d c source
    L.src z = .inl (if source then p.layout.src c.val else p.layout.dst c.val) ∧
      L.dst z = .inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩ ∧
      L.width z = (descriptor p.layout bin perm m binName c (some (d,true))).span := by
  let t := partition p.layout bin perm m
  let j := blocks p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
  have hg := t.attach_include G a (cutSlot p.layout bin perm m a d c source)
  refine ⟨?_,?_,?_⟩
  · cases source <;> rfl
  · change Sum.inr ((t.parallel G).attach (t.includePort a (cutSlot p.layout bin perm m a d c source))) = _
    rw [hg]
    cases source <;> rfl
  · cases source <;> exact descriptor_width p.layout bin perm m binName c (some (d,true))

end Shortening.StaticRows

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

/-- Regional local records inherit any common multiplicative singleton bound. -/
theorem localRecords_of_singletons (ex : Bool) (prior payload newPrior newPayload : N.Site → ℕ)
    (C : ℕ) (h : ∀ v, localRecords N ex newPrior newPayload (fun u => u = v) ≤
      C * localRecords N ex prior payload (fun u => u = v)) (test : N.Site → Prop) :
    localRecords N ex newPrior newPayload test ≤ C * localRecords N ex prior payload test := by
  let near := univ.filter test
  have he : test = fun u => id u ∈ near := by funext u; apply propext; simp [near]
  rw [he,localRecords_near N ex newPrior newPayload id near,localRecords_near N ex prior payload id near,
    mul_sum]
  exact sum_le_sum (fun v _ => h v)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedWidths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals Inherited
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm) (v : p.layout.Site)

/-- The output has precisely the original external port width at each inherited site. -/
theorem output_portWidth [Fintype P] :
    portWidth (output e p bin perm positive first q).layout (.inl v) = portWidth p.layout v := by
  let G := (output e p bin perm positive first q).layout
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  exact Fintype.sum_equiv ports _ _ fun _ => rfl

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

namespace Gadget

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedProfileCounts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing.Profile Word VPVNP.VerifierNetwork ParseBatchSort

/-- A count tuple occurs among the joint profiles exactly when its entries sum to the matched
block count. One witness word orders all occurrences by their letter. -/
theorem profile_iff_total {A j : ℕ} (p : Fin A → ℕ) : p ∈ profiles A j ↔ ∑ a, p a = j := by
  constructor
  · rintro hp
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    simpa using (cableWidth u rfl (fun _ => 1)).symm
  · intro hj
    let e := letters p hj
    let word : Fin j → Fin A := fun i => (e.symm i).1
    refine Finset.mem_image.mpr ⟨word, Finset.mem_univ _, ?_⟩
    funext a
    change (Finset.univ.filter fun i => word i = a).card = p a
    rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_sigma]
    simp [word]

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- Geometry and guard have exactly the values obtained before appending local records. -/
theorem joint_geometry (x : σ → Bool) (z : Geo) :
    (joint source geometry emit).eval x (.inl (.inl z)) = geometry.eval (source.eval x) (.inl z) := by
  simp [joint,Frame.subst_eval]

/-- Each appended record sees exactly the evaluated pre-cut inputs and post-cut directory,
including the flag if the emitter uses it for invalid profiles. -/
theorem joint_words (x : σ → Bool) (z : Word) :
    (joint source geometry emit).eval x (.inl (.inr z)) =
      emit.eval (Sum.elim (source.eval x) (geometry.eval (source.eval x))) z := by
  simp only [joint,Frame.subst_eval,Frame.select_eval,Sum.elim_inl,Sum.elim_inr,Frame.withInput_eval_inr]
  congr 1
  funext j
  cases j <;> simp

variable {Old New : Type*} [Fintype Old] [Fintype New]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCircuit

open ParseBatchSort VPVNP.VerifierNetwork Shortening

variable {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m) {A : Type}

/-- The physical branch indexed by accepted words has exactly those count values. -/
theorem branches_count {w : ℕ} (j : A → ℕ) (room : ∀ a, j a < 2^w)
    (b : {bits : HistogramBits e w // Accepted e j bits}) (a : A) (t : Fin e.count) :
    (((branches e j room) b a).val t) = value (b.val a t) := rfl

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

variable (x : I w → ℕ)

private theorem tie_read (r : Fin n) : (tie w r).read x = bundleTie w x r := by
  simp [tie,bundleTie,RecordCode.read,field,port,PortCode.read,WidthExpr.eval,Op.apply,off,PoolCircuit.scale_eval]

/-- The emitted packet materializes the relocated actual staged records and the fixed
physical bundle ties. The incoming operands may be any values; on a genuine branch
the paid-box operand compiler provides exactly the actual multiplicity-dependent header. -/
theorem read_rows :
    (rows w).map (RecordCode.read x) =
      ((decode w (fun i => x (.inr (.inr (.inl i))))).map (fun r => withBoxID (x (.inr (.inl ()))) (r.shift (x (.inl ()))))) ++
        List.ofFn (bundleTie w x) := by
  simp only [rows,PaidBox.decode,List.map_append,List.map_ofFn,Function.comp_def,List.map_cons,List.map_nil,tie_read]
  rfl

end Packing.BankPacket.Paid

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

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

/-- Equality with the two length-prefixed parts of the private packet wire format,
for every possible setting of the public arithmetic operands. -/
theorem encoded_words (position : e.Entry → ℕ) (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) :
    (Packet.fieldList Packet.record ((format e first v).2.map (RecordCode.read x))).length +
      (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length =
        wordCount e first v := by
  rw [← tape_eval, List.length_map,wordCount]
  congr 1
  rcases v with _ | _ | ⟨i,v⟩
  · rfl
  · rfl
  · simp [metadata,metadataSize,Packet.fieldList,factor_length]
    omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket Word Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Full static mass of the stored one-copy gadget matrix. -/
theorem paid_staticMass (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) :
    (PaidBox.tableFactor e position a v).staticMass =
      (PaidBox.arity e a v + 1)*(2^(PaidBox.arity e a v) + 1) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Factor.staticMass,PaidBox.arity]

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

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

/-- All operands that vary with the history or the relocation leave the public
guard size fixed, including the profile's selector width. -/
theorem emitted_recordNodes (first : Fin D × Bool) (v : TemplateSite e) (x : (format e first v).1 → ℕ) :
    Directory.recordNodes ((format e first v).2.map (RecordCode.read x)) = guardNodes e first v := by
  rcases v with _ | _ | ⟨i,v⟩ <;>
    simp [guardNodes,Directory.recordNodes,format,origin,terminal,Paid.rows,OAI.Computability.BorderVNP.Packing.BankPacket.ordered,OAI.Computability.BorderVNP.Packing.BankPacket.zero,OAI.Computability.BorderVNP.Packing.BankPacket.ties,OAI.Computability.BorderVNP.Packing.BankPacket.Paid.tie,
      Record.guardMassBound,RecordCode.read,Word.WidthExpr.eval,List.map_ofFn,Function.comp_def]

/-- Exact charge for the one-copy table entry stored at each seed site. -/
theorem emitted_tableNodes (position : e.Entry → ℕ) (v : TemplateSite e) :
    Directory.tableNodes (metadata e position v) = stored e v := by
  rcases v with _ | _ | ⟨i,v⟩ <;> simp [Directory.tableNodes,metadata,stored,paid_staticMass]

private theorem skip_ofFn {n : ℕ} {α β : Type*} (f : α → Option β) (g : Fin n → α)
    (h : ∀ i, f (g i) = none) : (List.ofFn g).filterMap f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨a,ha,he⟩ := List.mem_filterMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rw [h i] at he
  cases he

private theorem origin_blocks {A : ℕ} (x : SiteInput D A → ℕ) (first : Fin D × Bool)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((origin m first).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [origin,OAI.Computability.BorderVNP.Packing.BankPacket.ordered,OAI.Computability.BorderVNP.Packing.BankPacket.zero,OAI.Computability.BorderVNP.Packing.BankPacket.ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

private theorem terminal_blocks {A : ℕ} (x : SiteInput D A → ℕ) (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((terminal m).map (RecordCode.read x)) = [] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [terminal,OAI.Computability.BorderVNP.Packing.BankPacket.ordered,OAI.Computability.BorderVNP.Packing.BankPacket.zero,OAI.Computability.BorderVNP.Packing.BankPacket.ties,List.map_ofFn,Function.comp_def,RecordCode.read,resolve]
  rintro r (⟨_,rfl⟩ | rfl | ⟨_,rfl⟩) <;> rfl

/-- Resolution of the sole public paid-box reference in the full cell's
directory; the bundle ties and lane equalities introduce no other block. -/
theorem paid_blocks {n : ℕ} (w : Fin n → ℕ) (x : Paid.Input n (∑ r,w r) → ℕ)
    (boxes : List (List Factor)) :
    Directory.resolvedRows boxes ((Paid.rows w).map (RecordCode.read x)) =
      [⟨x (.inl ()) + x (.inr (.inr (.inl (some none)))), x (.inr (.inr (.inl none))),
        ∑ r,w r, boxes.getD (x (.inr (.inl ()))) []⟩] := by
  change (_ : List Record).filterMap (resolve boxes) = _
  simp [Paid.read_rows,PaidBox.decode,Paid.withBoxID,Record.shift,resolve,List.map_ofFn,Function.comp_def]
  rw [skip_ofFn _ _ (fun _ => rfl),skip_ofFn _ _ (fun _ => rfl)]
  rfl

/-- Static resolved sweep cost and expanded traversal count of the actual site
rows, as used in the merged cell compiler. -/
theorem emitted_blocks (position : e.Entry → ℕ) (first : Fin D × Bool) (boxes : List (List Factor))
    (j : ℕ) (h : Fin e.count → ℕ) (v : TemplateSite e) (x : (format e first v).1 → ℕ)
    (hx : ResolvedOperands e position first boxes h v x) :
    let bs := Directory.resolvedRows boxes ((format e first v).2.map (RecordCode.read x))
    Directory.blockNodes bs = sweepNodes e v ∧
      (bs.map fun b => b.copies*b.factors.length).sum = bankUses e j h v := by
  rcases v with _ | _ | ⟨i,v⟩
  · dsimp only [format]
    rw [origin_blocks (m := m) (A := e.count) x first boxes]
    exact ⟨rfl,rfl⟩
  · dsimp only [format]
    rw [terminal_blocks (m := m) (D := D) (A := e.count) x boxes]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hid,hcount⟩ := hx
    dsimp only [format]
    rw [paid_blocks (PaidBox.widths (e.net i) v) x boxes,hid,hcount]
    simp [Directory.blockNodes,sweepNodes,bankUses,paid_staticMass]

open CellSparse.Packet.Source ParseBatchSort BankBoxOrdinal

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals BankCharges
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private theorem staticLoad_le (first : Fin D × Bool) (v : TemplateSite e) :
    staticLoad e first v ≤ templateBound e :=
  (Finset.single_le_sum (fun i _ => Nat.zero_le (staticLoad e first i)) (Finset.mem_univ v)).trans
    (Finset.single_le_sum (fun u _ => Nat.zero_le (∑ i, staticLoad e u i)) (Finset.mem_univ first))

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private theorem oldSlab_le (prior payload : (G e p bin perm positive first q).Site → ℕ) (v : p.layout.Site) :
    incidentWidth p.layout v + portWidth p.layout v ≤
      localRecords (G e p bin perm positive first q) true prior payload (fun u => u = .inl v) := by
  let L := G e p bin perm positive first q
  let old : L.Site := .inl v
  have hw := output_incidentWidth_le e p bin perm positive first q v
  have hp := output_portWidth e p bin perm positive first q v
  apply (Nat.add_le_add hw hp.symm.le).trans
  have h := local_incidence_le L true prior payload old (fun _ => True) L.width bits
    (fun c => Nat.le_add_left _ 1) (fun t => Nat.le_add_left _ 1)
  let equiv : Inherited.Incident L old ≃ {c : L.Edge // True ∧ (L.src c = old ∨ L.dst c = old)} :=
    Equiv.subtypeEquivRight fun _ => ⟨fun hc => ⟨trivial,hc⟩,And.right⟩
  have he := Fintype.sum_equiv equiv (fun c => L.width c.val) (fun c => L.width c.val) (fun _ => rfl)
  refine (Nat.add_le_add_right he.le _).trans ?_
  convert! h using 1
  congr! 3

/-- Complete local history and payload on any region of an actual sewn output.
The right hand side uses the retained physical-record estimate for that very
histogram. In particular the multiplier is independent of the attained copy
counts, the number of sites and the cover level. -/
theorem output_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (test : (G e p bin perm positive first q).Site → Prop) :
    localRecords (G e p bin perm positive first q) ex
        (nextPrior e p bin perm positive first q prior) (nextPayload e p bin perm positive first q payload) test ≤
      loadMultiplier e * localRecords (G e p bin perm positive first q) ex
        (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  let L := G e p bin perm positive first q
  let hist : L.Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : L.Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  let newHist := nextPrior e p bin perm positive first q prior
  let newPay := nextPayload e p bin perm positive first q payload
  apply localRecords_of_singletons L ex hist pay newHist newPay
  intro v
  let M := localRecords L ex hist pay (fun u => u = v)
  have one : 1 ≤ M := one_le_siteRecords L ex hist pay v
  let rows := tieRows L (gathered e p bin perm positive first q v) v
  have row : rows ≤ M := tieRows_le L ex hist pay _ v
  have hrow := Nat.mul_le_mul_left 1100 row
  have hstatic := Nat.mul_le_mul_left (templateBound e) one
  rw [Nat.mul_one] at hstatic
  have hswap := exchange_site_records L ex hist pay newHist newPay v
  change _ + boxCost ex (hist v) (pay v) = M + boxCost ex (newHist v) (newPay v) at hswap
  change _ ≤ loadMultiplier e * M
  rw [loadMultiplier,Nat.add_mul,Nat.add_mul,Nat.add_mul,one_mul,Nat.add_mul,one_mul]
  rcases v with old | ⟨a,v⟩
  · cases ex with
    | false =>
      change _ + (prior old + 1) = M + (prior old + 1100*rows + 1) at hswap
      omega
    | true =>
      have hs : incidentWidth p.layout old + portWidth p.layout old ≤ M :=
        oldSlab_le e p bin perm positive first q hist pay old
      change _ + (prior old + (1+payload old)) =
        M + ((prior old+1100*rows)+(1+(payload old+(incidentWidth p.layout old+portWidth p.layout old)))) at hswap
      omega
  · have hs := staticLoad_le e first v
    cases ex with
    | false =>
      change _ + 1 = M + (staticLoad e first v+1100*rows+1) at hswap
      omega
    | true =>
      have ht := BankCharges.tile_le e p bin perm positive first q true prior payload
        (fun u => u = (.inr ⟨a,v⟩ : L.Site))
      have hv : sparse e v + volume e (blocks p.layout bin perm m a) (q a).val v ≤ BankCharges.bound e * M := by
        let site : L.Site := .inr ⟨a,v⟩
        let f := BankCharges.charge e p bin perm positive first q true
        have h := Finset.single_le_sum (fun z _ => Nat.zero_le (if z = site then f z else 0)) (Finset.mem_univ site)
        exact (by simpa only [testedWidth,ite_true] using h : f site ≤ testedWidth f (fun z => z = site)).trans ht
      change _ + (0+(1+bankUses e (blocks p.layout bin perm m a) (q a).val v)) =
        M + ((staticLoad e first v+1100*rows)+(1+volume e (blocks p.layout bin perm m a) (q a).val v)) at hswap
      omega

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

end Packing.Inherited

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

/-- Exact number of inherited band ties and external-port ties charged at the
old site, expressed in terms of its original local packet. -/
theorem old_tieRows [Fintype P] :
    tieRows (L e p bin perm positive first q) (gathered e p bin perm positive first q (.inl v)) (.inl v) =
      Fintype.card (Incident p.layout v) * Fintype.card (Band D) + Fintype.card {t : P // p.layout.attach t = v} := by
  let G := L e p bin perm positive first q
  let ports : {t : P // G.attach t = .inl v} ≃ {t : P // p.layout.attach t = v} :=
    Equiv.subtypeEquivRight fun _ => ⟨Sum.inl.inj,congrArg Sum.inl⟩
  have hw := Fintype.card_congr (tiedWiresEquiv e p bin perm positive first q v)
  rw [Fintype.card_prod] at hw
  exact congrArg₂ (· + ·) hw.symm (Fintype.card_congr ports)

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedSiteCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- Carrying the old complete bank and factor observations adds exactly the
previous input width to the cumulative expanded budget. -/
theorem Site.expandedLoad_retain (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).expandedLoad = s.expandedLoad + s.incoming := by
  simp only [expandedLoad,Directory.visitCount_eq,s.retain_occurrences]
  change s.work + s.incoming + s.directory.occurrences.length = _
  omega

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G_C247 e p bin perm positive first q).Edge ↪ Fin next)

/-- The actual cut-descriptor enumeration has the cardinal charged at its
owning physical site, including the retained self-loop convention. -/
theorem layerCuts_length :
    (layerCuts e p bin perm binName positive first q old oldID newID portID).length =
      tieRows (G_C247 e p bin perm positive first q) (gathered e p bin perm positive first q (.inl old)) (.inl old) := by
  rw [old_tieRows e p bin perm positive first q old]
  simp [layerCuts,LayerRow]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBirthCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing BankCharges BankPacket Shortening Shortening.StaticRows
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The complete intrinsic site directory created by a frozen seed template
with appended clipped equalities. The formulas hold for all installed bit
addresses and every attained count vector. -/
theorem Site.birth_metrics (s : Site) (position : e.Entry → ℕ) (first : Fin D × Bool)
    (v : TemplateSite e) (x : (format e first v).1 → ℕ) (extra : List Record) (j : ℕ) (h : Fin e.count → ℕ)
    (hb : s.boxes = metadata e position v)
    (hr : s.rows = (format e first v).2.map (RecordCode.read x) ++ extra)
    (he : ∀ r ∈ extra, ∃ n w a b, r = .equal n w a b)
    (hx : ResolvedOperands e position first s.boxes h v x) :
    s.staticNodes = InheritedBank.staticLoad e first v + 1034*extra.length ∧
      s.expandedLoad = s.work + bankUses e j h v := by
  let rs := (format e first v).2.map (RecordCode.read x)
  let bs := Directory.resolvedRows s.boxes rs
  have none : Directory.resolvedRows s.boxes extra = [] := by
    apply Directory.resolvedRows_wires
    intro r hm id b c st
    obtain ⟨n,w,a,d,rfl⟩ := he r hm
    simp
  have blocks : s.directory.blocks = bs := by
    change Directory.resolvedRows s.boxes s.rows = _
    rw [hr,Directory.resolvedRows_append,none,List.append_nil]
  have words := encoded_words e position first v x
  change (Packet.fieldList Packet.record rs).length +
    (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length = wordCount e first v at words
  obtain ⟨hw,hg⟩ := equalityCosts extra he
  have wg : (Packet.fieldList Packet.record s.rows).length = (Packet.fieldList Packet.record rs).length + 9*extra.length := by
    rw [hr]
    simp only [Packet.fieldList,List.length_cons,List.flatMap_append,List.length_append,hw,rs]
    omega
  have g : Directory.recordNodes s.rows = guardNodes e first v + 1025*extra.length := by
    rw [hr,Directory.recordNodes_append,emitted_recordNodes,hg]
  have t : Directory.tableNodes s.boxes = stored e v := hb ▸ emitted_tableNodes e position v
  obtain ⟨hs,hv⟩ := emitted_blocks e position first s.boxes j h v x hx
  change Directory.blockNodes bs = _ at hs
  change (bs.map fun b => b.copies*b.factors.length).sum = _ at hv
  constructor
  · rw [staticNodes,wg,g,t,blocks,hs,hb,InheritedBank.staticLoad]
    omega
  · rw [expandedLoad,Directory.visitCount,blocks,hv]

namespace PaidSite

variable (position : e.Entry → ℕ) (first : Fin D × Bool) (a : Fin e.count) (v : (e.net a).Site)
  (j : ℕ) (h : Fin e.count → ℕ) (incoming : ℕ)
  (starts : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ)

/-- The actual intrinsic paid birth directory has its fixed sparse template
cost and the exact copy-dependent work/visit volume of the physical output. -/
theorem born_charges :
    let w := PaidBox.widths (e.net a) v
    let born := born w (h a) incoming starts (PaidBox.tableFactor e position a v)
    let site : TemplateSite e := .inr (.inr ⟨a,v⟩)
    born.staticNodes = InheritedBank.staticLoad e first site ∧ born.expandedLoad = volume e j h site := by
  intro w state site
  let x := PaidBinding.fields w (h a) 0 0 (source w (h a) starts)
  have hb : state.boxes = metadata e position site := rfl
  have hr : state.rows = (format e first site).2.map (RecordCode.read x) ++ [] := by
    simp [state,Site.rows,born,PaidBinding.fragment,x,site,format,w]
  have hx : ResolvedOperands e position first state.boxes h site x := ⟨rfl,rfl⟩
  obtain ⟨hs,he⟩ := state.birth_metrics e position first site x [] j h hb hr (by simp) hx
  refine ⟨by simpa using hs,he.trans ?_⟩
  change (h a*(∑ r,w r)+h a*(∑ r,w r)) + h a = h a*(1+2*(∑ r,w r))
  ring

end PaidSite

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedProfileState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited BankSite BankJoint BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

variable (a : S) {ns ne np : ℕ} (siteID : (G_C249 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C249 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)

variable (binName : S → ℕ)

/-- The compact terminal hook block has one row per eligible old cable. -/
theorem hookRows_length (t : Fin D × Bool) :
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length =
      Fintype.card {z : p.layout.Edge // bin z = some (perm t.1 a)} := by
  simp [hookRows,eligible]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProfileBirthCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  Inherited InheritedBank BankPacket BankJoint BankSite BankCharges CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (a : S)

variable {ns ne np : ℕ} (siteID : (L_C264 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C264 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (binName : S → ℕ)

/-- The entire origin directory has precisely its static template and
the selected auxiliary rectangular capacity. -/
theorem origin_charges :
    let s := originSite e p bin perm positive first q a siteID edgeID portID
    let j := blocks p.layout bin perm m a
    s.staticNodes = staticLoad e first (.inl ()) ∧ s.expandedLoad = volume e j (q a).val (.inl ()) := by
  intro s j
  let x := originWords e (fields e p bin perm positive first q a siteID edgeID portID)
  have hrows : s.rows = (format e first (.inl ())).2.map (RecordCode.read x) ++ [] := by
    simp [s,originSite,Site.rows,format,x,fields,emitted,BankJoint.rows]
    rfl
  have h := s.birth_metrics e (fun _ => 0) first (.inl ()) x [] j (q a).val rfl hrows (by simp) trivial
  refine ⟨by simpa using h.1,?_⟩
  have hw : s.work = volume e j (q a).val (.inl ()) := rfl
  rw [← hw]
  simpa only [bankUses,Nat.add_zero] using h.2

/-- The terminal's actual compact hook rows each fit a distinct gather wire
charged at this exact newly inserted terminal. -/
theorem terminal_hooks_le (t : Fin D × Bool) :
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    (hookRows e p bin perm positive first q a siteID edgeID portID binName t).length ≤
      tieRows (L_C264 e p bin perm positive first q) (gathered e p bin perm positive first q site) site := by
  intro site
  rw [hookRows_length]
  let G := L_C264 e p bin perm positive first q
  let Old := {z : p.layout.Edge // bin z = some (perm t.1 a)}
  let E := {c : G.Edge // gathered e p bin perm positive first q site c ∧ (G.src c = site ∨ G.dst c = site)}
  let side (z : Old) := decide (positive z.val = t.2)
  let edge (z : Old) := seedHook e p bin perm a t.1 z (side z)
  have dst (z : Old) : G.dst (edge z) = site := by
    apply (hook_fields e p bin perm positive first q binName a t.1 z (side z)).2.1.trans
    have he : (if side z then positive z.val else !(positive z.val)) = t.2 := by
      cases hp : positive z.val <;> cases ht : t.2 <;> simp [side,hp,ht]
    rw [he]
    rfl
  let f (z : Old) : E := ⟨edge z,trivial,Or.inr (dst z)⟩
  let recover : G.Edge → Option p.layout.Edge :=
    Sum.elim (Sum.elim (fun z => some z.val.1) (fun z => some z.val.1)) (fun _ => none)
  have back (z : Old) : recover (f z).val = some z.val := by
    change recover (seedHook e p bin perm a t.1 z (side z)) = _
    cases side z <;> rfl
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext (Option.some.inj ((back x).symm.trans ((congrArg (fun z : E => recover z.val) h).trans (back y))))
  exact (Fintype.card_le_of_injective f inj).trans (Nat.le_add_right _ _)

/-- Exact costs of the terminal program before relocation. Every additional
word and guard comes from the actual stable cable-ordered hook row list. -/
theorem terminal_charges (t : Fin D × Bool) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let rows := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    let v : TemplateSite e := .inr (.inl t)
    s.staticNodes = staticLoad e first v + 1034*rows.length ∧
      s.expandedLoad = volume e (blocks p.layout bin perm m a) (q a).val v := by
  intro s rows v
  let x := terminalWords e (fields e p bin perm positive first q a siteID edgeID portID) t
  have hrows : s.rows = (format e first v).2.map (RecordCode.read x) ++ rows := by
    simp [s,terminalSite,Site.rows,format,x,fields,emitted,BankJoint.rows,v,rows]
    rfl
  have he : ∀ r ∈ rows, ∃ n w a b, r = .equal n w a b := by
    intro r hr
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨_,_,_,_,rfl⟩
  have h := s.birth_metrics e (fun _ => 0) first v x rows (blocks p.layout bin perm m a) (q a).val
    rfl hrows he trivial
  refine ⟨h.1,?_⟩
  have hw : s.work = volume e (blocks p.layout bin perm m a) (q a).val v := rfl
  rw [← hw]
  simpa only [v,bankUses,Nat.add_zero] using h.2

/-- The actual born terminal fits the cumulative static and expanded charges
propagated in the selected physical history. -/
theorem terminal_within (t : Fin D × Bool) (prior payload : p.layout.Site → ℕ) :
    let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let site := seedSite e p bin perm positive first q a (.inr (.inl t))
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior site ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload site := by
  obtain ⟨hs,hv⟩ := terminal_charges e p bin perm positive first q a siteID edgeID portID binName t
  refine ⟨hs.le.trans (Nat.add_le_add_left (Nat.mul_le_mul (by decide : 1034 ≤ 1100) ?_) _),hv.le⟩
  exact terminal_hooks_le e p bin perm positive first q a siteID edgeID portID binName t

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankRoundSites
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedBank InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (L_C265 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C265 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full syntax and expanded work/visit count of every installed program
fit the cumulative fields on this physical layout. Only the length of the
stable cut list enters the size bound. -/
theorem roundSites_charged (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L_C265 e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L_C265 e p bin perm positive first q).Site) :
    let s := installed e p bin perm positive first q binName position siteID edgeID portID old cuts v
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior v ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload v := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · dsimp only [installed,roundSites,nextPrior,Sum.elim_inl,nextPayload]
    rw [(old v).staticNodes_retain,(old v).expandedLoad_retain,hlen v,hin v,incoming_eq_widths p.layout v]
    exact ⟨Nat.add_le_add (hold v).1 (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right (hold v).2 _⟩
  · obtain ⟨hs,hv⟩ := origin_charges e p bin perm positive first q a siteID edgeID portID
    exact ⟨hs.le.trans (Nat.le_add_right _ _),hv.le⟩
  · exact terminal_within e p bin perm positive first q a siteID edgeID portID binName t prior payload
  · have h := PaidSite.born_charges e position first i v (blocks p.layout bin perm m a) (q a).val
      (incoming (L_C265 e p bin perm positive first q) (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩))
      (PaidSite.starts e p bin perm positive first q a i v edgeID portID)
    exact ⟨h.1.le.trans (Nat.le_add_right _ _),h.2.le⟩

/-- Every ordering of the canonical emitted cut list has the required physical
length, without any gate assumption concerning the classical cable enumeration. -/
theorem cuts_length_of_perm {oldE : ℕ} (oldID : p.layout.Edge ↪ Fin oldE)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID)) (v : p.layout.Site) :
    (cuts v).length = tieRows (L_C265 e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v) :=
  (sorted v).length_eq.trans (layerCuts_length portID e p bin perm binName positive first q v oldID edgeID)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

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

-- OAI.Computability.BorderVNP.ShortenPublicParallelFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open PublicSegments PublicEndpoints Crossing Packing.Word ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {B : Type*} [Fintype B] {copies V E w : ℕ}

/-- Inverting the stable name recovers the child and the original row. -/
theorem unflat_flat (i : Fin copies) (r : Fin V) : finProdFinEquiv.symm (flat i r) = (i,r) :=
  finProdFinEquiv.symm_apply_apply _

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicParallelNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryDenseReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Packing Shortening Epoch Catalog StaticRows PublicRelative PublicSegments
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E w : ℕ} {K : Type*} {P Data : Type} {bits : P → ℕ}

namespace Directory

variable {p : PlacedPack D P bits K (Cube D) lev} (a : Directory p V E)
    (S : Finset (HyperbolicHost (Cube D)))
    (field : PublicSegments.FieldBit (↥S) (Cube D) (lev+1) → Data)

/-- Saving the cable order preserves every actual site name. -/
theorem dense_sites : a.dense.sites = a.sites := rfl

end Directory

namespace Stage

variable {m copies d d' nSeeds nSites : ℕ} [NeZero D] [Field K] {B : Type} [Fintype B]
    {child : Fin copies → PlacedPack D P bits K (Cube D) d} (s : Stage m B d' child)
    (e : PaidIdentity K D m)

end Stage
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankPublicNodes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse InheritedBank
open scoped Classical

/-- The bound on the full stored program also bounds its public fields. -/
theorem Site.publicNodes_le_staticNodes (s : Site) : s.publicNodes ≤ s.staticNodes := by
  unfold publicNodes staticNodes Directory.tableNodes
  omega

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

variable {ns ne np : ℕ} (siteID : (L_C301 e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L_C301 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- A physical sorting and sewing stage propagates the public count even when
the immutable private arrays at retained sites are much larger than the
input public allowance. A new template site has a fixed birth charge. -/
theorem roundSites_public_charged (prior : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).publicNodes ≤ prior v)
    (hlen : ∀ v, (cuts v).length = tieRows (L_C301 e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L_C301 e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).publicNodes ≤
      nextPrior e p bin perm positive first q prior v := by
  change SiteShape e p S at v
  rcases v with v | v
  · dsimp only [roundSites,nextPrior,Sum.elim_inl]
    rw [Site.publicNodes_retain,hlen]
    exact Nat.add_le_add (hold v) (Nat.mul_le_mul_right _ (by decide : 1034 ≤ 1100))
  · have hs := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID old cuts
      (fun u => (old u).staticNodes) (fun u => (old u).expandedLoad) hin (fun _ => ⟨le_rfl,le_rfl⟩) hlen (.inr v)
    exact (Site.publicNodes_le_staticNodes _).trans hs.1

end Packing.Inherited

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

-- OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

variable [Fintype P]

variable (data : ∀ i, RecordData (child i).pack.layout)

variable (e : PaidIdentity K D m) (q : s.Index e)

private theorem within_of_result_load (result : RecordData (s.result e q).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (load : ∀ t, localRecords (s.result e q).pack.layout ex result.prior result.payload
      (fun v => productTileName d' ((s.result e q).site v) = t) ≤
      loadMultiplier e * s.resultLocalRecords e q ex (fun i => (data i).prior) (fun i => (data i).payload) t) :
    RecordsWithin (s.result e q) result ex (loadMultiplier e*C*k*T) := by
  let prior := fun i => (data i).prior
  let payload := fun i => (data i).payload
  have cap := cert q ex prior payload (T-1) (fun i t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact old i t)
  rw [show 1+(T-1) = T by omega] at cap
  have unit : 1 ≤ loadMultiplier e := by unfold loadMultiplier; omega
  intro t
  calc
    _ ≤ loadMultiplier e + loadMultiplier e * s.resultLocalRecords e q ex prior payload t := Nat.add_le_add unit (load t)
    _ = loadMultiplier e * (1+s.resultLocalRecords e q ex prior payload t) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ loadMultiplier e * (C*k*T) := Nat.mul_le_mul_left _ (cap t)
    _ = _ := by simp only [Nat.mul_assoc]

/-- The prepared dense geometric certificate bounds every tile of the cumulative result. -/
theorem bankRecordData_within (data : ∀ i, RecordData (child i).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin (s.result e q) (s.bankRecordData e q data) ex (loadMultiplier e*C*k*T) := by
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact output_load_le e s.input s.label s.perm s.orient (0,false) q ex
    (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) _

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkParallel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ : Type*} [Fintype σ] {w : ℕ}
variable {fan V : ℕ}

/-- Holes in the parallel row numbering come from the corresponding child
rectangle. All other entries retain the exact previous extent. -/
theorem parallel_covers {X : Fin fan → Type*} (names : ∀ i, X i ↪ Fin V) (amount : ∀ i, X i → ℕ)
    (children : Frame σ (Fin fan × Fin V × Fin w)) (x : σ → Bool)
    (h : ∀ i, Covers (names i) (amount i) (children.select fun z => (i,z)) x) :
    Covers (parallelName names) (fun z => amount z.1 z.2) (parallelRows children) x := by
  have atRow (i : Fin fan) (r : Fin V) (j : Fin w) :
      (parallelRows children).eval x (flat i r,j) = children.eval x (i,r,j) := by
    simp only [parallelRows,Frame.select_eval,unflat_flat]
  constructor
  · rintro ⟨i,v⟩
    change value (fun j => (parallelRows children).eval x (flat i (names i v),j)) = amount i v
    simpa only [atRow,Frame.select_eval] using (h i).live v
  · intro i hi
    obtain ⟨⟨a,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hr : r ∉ Set.range (names a) := fun he => hi ((parallelName_mem names a r).mpr he)
    change value (fun j => (parallelRows children).eval x (flat a r,j)) = 0
    simpa only [atRow,Frame.select_eval] using (h a).hole r hr

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNamedReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

/-- The selected histogram is recovered at every physical seed and term. -/
theorem word_value {I Bin : Type} [Fintype I] [Fintype Bin] {level old : ℕ}
    {child : Fin k → PlacedPack D P bits K I old} (stage : Stage m Bin level child)
    (room : ∀ a, stage.matched a < 2^w) (hist : stage.Index e) (a : (I → Deck (level+1)) × Bin) (t : Fin e.count) :
    (hist a).val t = value (fun j => word stage room hist (a,t,j)) := by
  let E := branches e stage.matched room
  let g := E.symm hist
  have hv := branches_count e stage.matched room g a t
  change (E g a).val t = _ at hv
  rw [show E g = hist from E.apply_symm_apply hist] at hv
  exact hv

end PackedHistoryCircuit.Normalized.NamedReceipt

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

-- OAI.Computability.BorderVNP.PackedBankPublicReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening CellSparse
open scoped Classical

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round CellSparse
open scoped Classical
attribute [local instance] portFintype

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- Every selected private program's public fields fit its own computed prior allowance. -/
theorem privatePrograms_public_le (hold : ∀ j v, (old j v).program.publicNodes ≤ (data j).prior v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.publicNodes ≤ (s.bankRecordData e q data).prior v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_public_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (data u.1).prior u.2) (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm)
    (fun u => hold u.1 u.2) (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts
      oldID (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h

/-- Expanded work and visits fit the separate payload allowance. No private factor
body is added to the public allowance in this estimate. -/
theorem privatePrograms_expanded_le (hold : ∀ j v, (old j v).program.expandedLoad ≤ (data j).payload v)
    (v : (s.result e q).pack.layout.Site) :
    (s.privatePrograms e q old sites edges ports seeds number v).program.expandedLoad ≤ (s.bankRecordData e q data).payload v := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  have h := roundSites_charged e s.input s.label s.perm s.orient (0,false) q seeds number sites edges ports previous cuts
    (fun u => (previous u).staticNodes) (fun u => (data u.1).payload u.2)
    (fun u => (old u.1 u.2).size.trans (s.input_incoming u.1 u.2).symm) (fun u => ⟨le_rfl,hold u.1 u.2⟩)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q seeds edges ports cuts oldID
      (fun u => Layer.ordered_perm s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges)) v
  rcases v with oldV | fresh <;> exact h.2

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankProgramCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening
open scoped Classical

/-- Public words and separately charged expanded work fit the corresponding record fields
on every tested region, in either mode. -/
theorem bankRecords_le {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (pr : Site.Programs N) (data : Epoch.Round.RecordData N) (ex : Bool)
    (hold : ∀ v, (pr v).program.publicNodes ≤ data.prior v ∧ (pr v).program.expandedLoad ≤ data.payload v)
    (test : N.Site → Prop) :
    localRecords N ex pr.bankFields.prior pr.bankFields.payload test ≤ localRecords N ex data.prior data.payload test := by
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  by_cases h : test v
  · have hv := hold v
    cases ex <;> simp only [h,ite_true,boxCost,recordCost,Bool.false_eq_true,ite_false,Nat.add_zero,
      Site.Programs.bankFields,Subdivision.publicProgramData] <;> omega
  · simp [h]

end Packing.Inherited

namespace PackedHistoryCircuit.Normalized.Program

open Cover Crossing Shortening Shortening.Adaptive Packing Packing.Inherited InheritedBank Epoch.Round
open scoped Classical
attribute [local instance] portFintype

variable {D m k rounds : ℕ} [NeZero D] {I P K : Type} [Fintype P] [Fintype I] [Field K] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin rounds → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenEnrichedKernelPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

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

variable {D m k lev old : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I B P : Type} [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I old}
variable (s : Stage m B lev child) (room : ∀ a, s.matched a < 2^w) (q : s.Index e)

/-- On the selected real histogram, the sum gate reads the matched count and
each paid template reads its own multiplicity. -/
theorem named_counts {src : Frame σ (((I → Deck (lev+1)) × B) × Fin e.count × Fin w)} {x : σ → Bool}
    (read : src.eval x = NamedReceipt.word s room q)
    (f : Frame σ (((I → Deck (lev+1)) × B) × Option (Fin e.count) × Fin w))
    (hf : ∀ a, let h := fun i => value (fun j => src.eval x (a,i,j))
      (∑ i, h i) < 2^w → ∀ t : Option (Fin e.count), value (fun j => f.eval x (a,t,j)) = t.elim (∑ i, h i) h) :
    ∀ a (t : Option (Fin e.count)), value (fun j => f.eval x (a,t,j)) = t.elim (s.matched a) (q a).val := by
  intro a t
  have h (i : Fin e.count) : value (fun j => src.eval x (a,i,j)) = (q a).val i := by
    rw [read]
    exact (NamedReceipt.word_value s room q a i).symm
  have ht : ∑ i, (q a).val i = s.matched a := (profile_iff_total (q a).val).mp (q a).property
  have hh := hf a
  dsimp only at hh
  simp only [h,ht] at hh
  exact hh (room a) t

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
local notation3 (prettyPrint := false) "sites" => siteCapacity e (k*V) n

variable (a : NodeFields (A := A) (k := k) (V := V) (E := E) (n := n) (np := np) (w := w) e B σ)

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
local notation3 (prettyPrint := false) "site" => siteRows e s.input (parallelName names) seedID
local notation3 (prettyPrint := false) "program" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => old z.1 z.2) cuts
local notation3 (prettyPrint := false) "savedN" => ((s.result e q).dense pdir.cables).pack.layout

/-- Specialization to the actual named branch, including its dense cable save.
The external site pointers, widths and holes come from the static public
port rectangle. No private work word is supplied for the successor. -/
theorem node_covers (room : ∀ t, s.matched t < 2^w) (x : σ → Bool)
    (hsite : pdir.sites = site)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents savedN pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (addr : ∀ p, src.host (port p) = (pdir.dense.sites ((savedN).attach p)).val)
    (sizes : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0) (space : ∀ v, (program v).size < 2^w) :
    Covers pdir.dense.sites (fun v => (program v).work) (column (node e seedID src) false) x ∧
      Covers pdir.dense.sites (fun v => (program v).size) (column (node e seedID src) true) x := by
  let y := (constants σ).eval x
  have prev := parallel_covers names (fun i v => (old i v).size) (childRows e src) y
    (fun i => by
      obtain ⟨hl,hh⟩ := childOK i
      constructor
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hl
      · simpa only [childRows,Frame.select_eval,Frame.initial_eval,Function.comp_apply,y,constants_eval,
          Sum.elim_inl] using hh)
  have gg : (guesses e src).eval y = NamedReceipt.word s room q := by
    funext i
    simpa only [guesses,Frame.initial_eval,Function.comp_apply,y,constants_eval,Sum.elim_inl] using congrFun hist i
  have hh := named_counts e s room q gg (counts e src) ((exists_counts (guesses e src)).choose_spec.2 y)
  have cw := (exists_round e seedID (parallelRows (childRows e src)) (counts e src)).choose_spec.2 s.input s.label
    s.perm s.orient (0,false) q binName position (parallelName names) pdir.cables port _ cuts y prev hh (hsite ▸ space)
  have cp := TerminalCells.named_endpoints src.siteFit src.saved src.host src.width savedN pdir.dense.sites
    pdir.dense.cables pdir.dummy port x ready addr sizes fits holes
  simp only [Directory.dense_sites] at cp ⊢
  have hin (v) : (program v).incoming = incoming savedN v :=
    (roundSites_incoming e s.input s.label s.perm s.orient (0,false) q binName position pdir.sites pdir.cables port
      (fun z => old z.1 z.2) cuts v).trans (dense_incoming (s.result e q).pack.layout pdir.cables v).symm
  rw [← hsite] at cw
  have ⟨_,hw,he⟩ := (exists_directory (physical e src) (work e seedID src)).choose_spec
  have ok := directory_covers (physical e src) (work e seedID src) savedN pdir.sites pdir.dense.cables port cp
    program hin cw space (words e seedID src) (hw y) (he y)
  have transfer (b : Bool) (length : (savedN).Site → ℕ)
      (h : Covers pdir.sites length (column (words e seedID src) b) y) :
      Covers pdir.sites length (column (node e seedID src) b) x := by
    obtain ⟨live,unused⟩ := h
    constructor
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using live
    · simpa only [column,node,Frame.select_eval,Frame.subst_eval,y] using unused
  exact ⟨transfer false _ ok.1,transfer true _ ok.2⟩

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPorts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicCapacity
open Shortening.Adaptive Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D m k V E n np d lev : ℕ} [NeZero D] {K Bin P : Type} [Field K] [Fintype Bin] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (p : Ports np) (id : P ↪ Fin np)

/-- Static exterior words of the selected dense output, obtained entirely
from the input columns and the fixed row-major placement. -/
theorem Ports.sewn (hs : pdir.sites = siteRows e s.input (parallelName names) seed)
    (old : ∀ i, p.Reads (child i).pack.layout (names i) id)
    (holes : ∀ i, i ∉ Set.range id → p.width i = 0) :
    (p.parallel k V).Reads ((s.result e q).dense pdir.cables).pack.layout pdir.dense.sites (Parallel.portRows k id) := by
  have pair (i : Fin k) (a : P) : finProdFinEquiv.symm (Parallel.portRows k id (i,a)) = (i,id a) :=
    finProdFinEquiv.symm_apply_apply _
  constructor
  · rintro ⟨i,a⟩
    simp only [Ports.parallel,pair,(old i).attach,Directory.dense_sites,hs]
    change i.val*V+(names i ((child i).pack.layout.attach a)).val = (names i ((child i).pack.layout.attach a)).val+V*i.val
    ac_rfl
  · rintro ⟨i,a⟩
    simpa only [Ports.parallel,pair] using (old i).size a
  · intro z hz
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective z
    have hr : r ∉ Set.range id := by rintro ⟨a,rfl⟩; exact hz ⟨(i,a),rfl⟩
    simpa only [Ports.parallel,Equiv.symm_apply_apply] using holes r hr

variable {s₀ : Shape} (N : Network D P bits) (rows : Rows s₀ N) (route : N.WireRoutes)
    (extra : ℕ) (fits : ∀ e, route.interior e ≤ extra)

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

local notation3 (prettyPrint := false) "Pre" => WidthInput Old A k V e.count w

variable (seed : A ↪ Fin n) (host width : Fin np → ℕ) (fit : siteCapacity e (k*V) n ≤ 2^w)

variable (geom : Frame ((Fin k × Old) ⊕ (A × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))

/-- The stored widths are precisely the gate result on the assigned old rows,
current histogram, and selected saved geometry of this same node. -/
theorem jointNode_words (x : Pre → Bool) (i : Fin (siteCapacity e (k*V) n)) (b : Bool) (j : Fin w) :
    (jointNode e seed host width fit geom).eval x (.inl (.inr (i,b,j))) =
      (node e seed (jointFields e host width fit)).eval
        (Sum.elim x ((shape e geom).eval x)) (i,b,j) := by
  have h := Retained.joint_words (Frame.initial id) (shape e geom) (node e seed (jointFields e host width fit)) x (i,b,j)
  have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
  simpa only [jointNode,hx] using h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Shortening.StaticRows Shortening.PublicParallel Cover
open PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)

local notation3 (prettyPrint := false) "Seeds" => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))

/-- Both returned directories use this one code for every physical branch. -/
theorem directorySeed_spec (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) :
    (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
      (parallelName fun j => (c j).val.names.sites) (r.directorySeed i).toEmbedding v).val) ∧
    ∀ z, ((r.directory i c q).cables z).val =
      (r.program.stage i c).cableNumber e (r.directorySeed i).toEmbedding q z :=
  by
    have castSpec {n : ℕ} (code : Seeds ≃ Fin n) (hn : n = Fintype.card Seeds)
        (old : (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) code.toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val = (r.program.stage i c).cableNumber e code.toEmbedding q z) :
        (∀ v, ((r.directory i c q).sites v).val = (siteRows e (r.program.stage i c).input
          (parallelName fun j => (c j).val.names.sites) (code.trans (finCongr hn)).toEmbedding v).val) ∧
          ∀ z, ((r.directory i c q).cables z).val =
            (r.program.stage i c).cableNumber e (code.trans (finCongr hn)).toEmbedding q z := by
      subst n
      exact old
    exact castSpec (r.seedCode i) (seedCard r i) (r.numbered i c q)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkReceipt
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Epoch Epoch.Round Cover PackedHistoryCircuit.Normalized
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PublicEndpoints NamedKernel Physical
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes) (i : Fin b)
variable (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)

local notation3 (prettyPrint := false) "child" => fun z : Fin k × src.StatePins last high V E w i.val => (c z.1).val.words z.2
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "actual" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim child actual) ∘ Sum.inl

/-- The raw physical node and the normalized named machine give the same
saved bits when each is run on its actual encoding of this histogram. -/
theorem geometry_words : geom = (r.program.advance i c q).val.words := by
  let g := (r.program.codec r.fits).word i.val i.isLt c q
  let pin := pinEquiv (I := Cube D) (B := fun i => (src.pattern i).bins.Bin)
    (depth := src.asPath.depth last high) (e := e) (fun _ => w) i
  have hword : g ∘ pin = actual := word_at_pin (B := fun i => (src.pattern i).bins.Bin)
    (lev := src.asPath.depth last high) (w := fun _ => w) i st (r.fits i c) q
  have heval := scheduled_eval (nodes i) pin id child g
  rw [hword] at heval
  have h := r.correct.next i.val i.isLt c (fun j => (c j).val.words) g q (fun _ => rfl) rfl
  change ((scheduled (nodes i) pin id).eval (Sum.elim child g) ∘ Sum.inl) = _ at h
  exact (funext fun z => (congrFun heval (.inl z)).symm).trans h

omit [NeZero D] [Field K] in
private theorem reads_saved {Q B : Type} {bs : Q → ℕ} {lev s t : ℕ}
    (p saved : PlacedPack D Q bs K (Cube D) lev) (dir : Directory p s t) (ns : Directory saved s t)
    (eq : saved = p.dense dir.cables) (ids : HEq ns dir.dense) {x : Inputs B s t w w → Bool}
    (ready : PublicEndpoints.Represents saved.pack.layout ns.sites ns.cables ns.dummy x) :
    PublicEndpoints.Represents (p.dense dir.cables).pack.layout dir.dense.sites dir.dense.cables dir.dummy x := by
  subst saved
  cases eq_of_heq ids
  exact ready

/-- The saved endpoint bits consumed by the work scan satisfy the real
padded directory on this very selected physical node output. -/
theorem geometry_endpoints :
    let dir := r.directory i c q
    PublicEndpoints.Represents (((st).result e q).dense dir.cables).pack.layout dir.dense.sites dir.dense.cables dir.dummy
      ((geom ∘ Sum.inr) ∘ Sum.inr) := by
  intro dir
  rw [r.geometry_words i c q]
  let result := r.program.advance i c q
  exact reads_saved ((st).result e q) result.val.placed dir result.val.names (r.stored i c q) (r.saved_names i c q)
    result.property.reads.geometry.names

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPublicCap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Epoch Epoch.Round Cover CellAddresses

open scoped Classical

variable {D : ℕ} {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {K : Type*} {lev : ℕ}
variable (p : PlacedPack D P bits K I lev) (program : Site.Programs p.pack.layout)

/-- The programmed site's numeric extent is bounded using only its public
descriptor prior, its separately charged expanded work, and the physical
incident words. The opaque body syntax is not used in this estimate. -/
theorem size_lt_of_bankWithin {B w : ℕ} (cap : RecordsWithin p program.bankFields true B)
    (word : 2*B < 2^w) (v : p.pack.layout.Site) : (program v).program.size < 2^w := by
  let data := program.bankFields
  let one := localRecords p.pack.layout true data.prior data.payload (fun u => u=v)
  have hw : (program v).program.work ≤ one := by
    apply (Nat.le_add_right _ _ : (program v).program.work ≤ (program v).program.expandedLoad).trans
    change data.payload v ≤ one
    simp [one,localRecords,testedWidth,boxCost,recordCost]
    omega
  have hi : (program v).program.incoming ≤ one := (program v).size.le.trans
    (wireCapacity_le p.pack.layout id v data.prior data.payload)
  have hb : one ≤ B := (OAI.Computability.BorderVNP.Epoch.localRecords_mono p.pack.layout true data.prior data.payload
    (fun u hu => congrArg (fun z => productAddress lev (p.site z)) (show u=v from hu))).trans
    ((Nat.le_add_left _ 1).trans (cap _))
  exact (Nat.add_le_add (hw.trans hb) (hi.trans hb)).trans_lt ((two_mul B).symm.trans_lt word)

end Packing.Inherited.WorkWords

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Shortening Packing Packing.Inherited InheritedBank
open scoped Classical

variable {D m k d lev : ℕ} [NeZero D] {K P I Bin : Type} [Field K] [Fintype P] [Fintype I] [Fintype Bin]
variable {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin lev child)
variable (e : PaidIdentity K D m) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable {V E np : ℕ} (site : (s.result e q).pack.layout.Site ↪ Fin V) (edge : (s.result e q).pack.layout.Edge ↪ Fin E)
variable (port : Fin k × P ↪ Fin np) (seeds : ((I → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (data : ∀ i, RecordData (child i).pack.layout)

/-- The true installed lineage at the selected output obeys its bank field
budget in both modes, before the destination's dense cable reindexing. -/
theorem privatePrograms_bankWithin {C T : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (hT : 0<T)
    (cap : ∀ i, RecordsWithin (child i) (data i) ex T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v) :
    RecordsWithin (s.result e q) (s.privatePrograms e q old site edge port seeds position).bankFields ex
      (loadMultiplier e*C*k*T) := by
  intro t
  have bounded := s.bankRecordData_within e q data cert ex T hT cap t
  have small := bankRecords_le (s.result e q).pack.layout (s.privatePrograms e q old site edge port seeds position)
    (s.bankRecordData e q data) ex (fun v =>
      ⟨s.privatePrograms_public_le e q old data site edge port seeds position (fun i u => (charge i u).1) v,
       s.privatePrograms_expanded_le e q old data site edge port seeds position (fun i u => (charge i u).2) v⟩)
    (fun v => productAddress lev ((s.result e q).site v) = t)
  exact (Nat.add_le_add_left small 1).trans bounded

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkInstalled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork

open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B σ : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype σ] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n)
variable (port : Fin k × P ↪ Fin np) (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
variable (src : NodeFields (A := ((Cube D → Deck (lev+1)) × Bin)) (k := k) (V := V) (E := E)
  (n := n) (np := np) (w := w) e B σ)
local notation3 (prettyPrint := false) "next" => s.privatePrograms e q old pdir.sites pdir.cables port binName position
local notation3 (prettyPrint := false) "saved" => ((s.result e q).dense pdir.cables).pack.layout
local notation3 (prettyPrint := false) "layers" => OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.Stage.cuts e s q pdir.cables port binName
local notation3 (prettyPrint := false) "tape" => roundSites e s.input s.label s.perm s.orient (0,false) q binName position
  pdir.sites pdir.cables port (fun z => (old z.1 z.2).program) layers

/-- The selected node computes both actual fields of the canonical
privatePrograms lineage in stable cut order. Word room follows from
the checked physical stage's resource factor and the incoming child
record caps. -/
theorem node_installed (room : ∀ a, s.matched a < 2^w) (x : σ → Bool)
    (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (childOK : ∀ i, Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) x)
    (hist : x ∘ src.guess = NamedReceipt.word s room q)
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (x ∘ src.saved))
    (attach : ∀ p, src.host (port p) = (pdir.dense.sites ((saved).attach p)).val)
    (width : ∀ p, src.width (port p) = bits p.2) (fits : ∀ i, src.width i < 2^w)
    (holes : ∀ i ∉ Set.range port, src.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    Covers pdir.dense.sites (fun v => (next v).program.work) (column (node e seed src) false) x ∧
      Covers pdir.dense.sites (fun v => (next v).program.size) (column (node e seed src) true) x := by
  have same (v) : (next v).program = tape v := by rcases v with v | z <;> rfl
  have bound := s.privatePrograms_bankWithin e q old pdir.sites pdir.cables port binName position data cert true hT cap charge
  have hfit (v) : (tape v).size < 2^w := by
    rw [← same v]
    exact size_lt_of_bankWithin (s.result e q) next bound word v
  simpa only [same] using node_covers e s names q pdir seed src port position binName
    (fun i v => (old i v).program) layers room x site childOK hist ready attach width fits holes hfit

end Packing.Inherited.WorkWords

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

include named in
/-- Keep the complete numerical width word, including zero holes, while
transporting the installed program through the actual second dense save. -/
theorem Covers.stored (measure : Site → ℕ)
    (h : Covers dir.sites (fun v => measure (installed v).program) f x) :
    Covers names.sites (fun v => measure ((carryPrivatePrograms p saved dir.cables eq (fin' := fin') installed v).program))
      f x := by
  subst saved
  cases eq_of_heq named
  exact h

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkPortPath
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening Shortening.Adaptive
open scoped Classical

/-- Repeating argument headers preserves their physical width and all holes. -/
theorem PortTable.Widths.parallel {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k V : ℕ) : (p.parallel k V).Widths (fun a => bits a.2) w := by
  constructor
  · rintro ⟨i,a⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (i,p.row a))).2) = bits a
    simpa only [Equiv.symm_apply_apply] using h.live a
  · intro i hi
    obtain ⟨⟨j,r⟩,rfl⟩ := finProdFinEquiv.surjective i
    have hv : r ∉ Set.range p.row := by rintro ⟨a,rfl⟩; exact hi ⟨(j,a),rfl⟩
    change p.fields.width ((finProdFinEquiv.symm (finProdFinEquiv (j,r))).2) = 0
    simpa only [Equiv.symm_apply_apply] using h.holes r hv
  · exact fun i => h.fit (finProdFinEquiv.symm i).2

/-- All nested width words are therefore known before a child or branch is selected. -/
theorem PortTable.Widths.path {P : Type} {p : PortTable P} {bits : P → ℕ} {w : ℕ} (h : p.Widths bits w)
    (k : ℕ) (V : ℕ → ℕ) (n : ℕ) : (p.path k V n).Widths (width bits k n) w := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.parallel k (V n)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Shortening.StaticRows Shortening.PublicParallel Shortening.PublicEndpoints
open Epoch Epoch.Round Cover PackedHistoryCircuit PackedHistoryCircuit.Normalized InheritedBank
open VPVNP.VerifierNetwork

open scoped Classical BorderVNP.Epoch.Cube

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {D m k V E n np w d lev : ℕ} [NeZero D] {K Bin P B Old : Type} [Field K] [Fintype Bin] [Fintype P]
variable [Fintype B] [Fintype Old] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (e : PaidIdentity K D m) (s : Stage m Bin lev child) (q : s.Index e)
variable (old : ∀ i, Site.Programs (child i).pack.layout) (names : ∀ i, (child i).pack.layout.Site ↪ Fin V)
variable (pdir : Directory (s.result e q) (siteCapacity e (k*V) n) E)
local notation3 (prettyPrint := false) "Seeds" => ((Cube D → Deck (lev+1)) × Bin)
variable (seed : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (p : Ports np) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 (prettyPrint := false) "sites" => siteCapacity e (k*V) n
local notation3 (prettyPrint := false) "nextPorts" => p.parallel k V
local notation3 (prettyPrint := false) "portRows" => Parallel.portRows k port
local notation3 (prettyPrint := false) "next" => s.privatePrograms e q old pdir.sites pdir.cables portRows binName position
local notation3 (prettyPrint := false) "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (siteFit : siteCapacity e (k*V) n ≤ 2^w)
variable (geom : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B (siteCapacity e (k*V) n) E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointNode (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom

include geom in
/-- Both true program fields appear at their actual saved site, and the
geometry is exactly the preceding physical pass. Static external pointer
provenance is propagated from the child rectangles. -/
theorem joint_image (site : pdir.sites = siteRows e s.input (parallelName names) seed)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z : Inputs B sites E w w => geom.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z : SavedPins B sites E w => (f).eval x (.inl (.inl z))) = fun z => geom.eval prior (.inl z : SavedPins B sites E w ⊕ Unit)) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  let src := jointFields (k := k) (V := V) (w := w) (Old := Old) (A := Seeds) (B := B) (E := E) e (nextPorts).host (nextPorts).width siteFit
  let full : WidthInput Old Seeds k V e.count w ⊕ (SavedPins B sites E w ⊕ Unit) → Bool := Sum.elim x ((OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x)
  have hg : (OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom).eval x = geom.eval prior := by
    funext z
    simp only [OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.shape,Frame.subst_eval]
    congr 1
    funext t
    rcases t with t | t <;> simp only [Frame.initial_eval,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,id_eq]
  have selected (i j) : full (src.child (i,j)) = y i (.inr (j.1,true,j.2)) := rfl
  have oldRead (i) : Covers (names i) (fun v => (old i v).program.size)
      (Frame.initial fun z => src.child (i,z)) full :=
    (input i).of_bits (fun _ _ => by simp only [Frame.initial_eval,assignedColumn,selected])
  have ep : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy (full ∘ src.saved) := by
    have eq : full ∘ src.saved = fun z => geom.eval prior (.inl (.inr (.inr z))) := by
      funext z
      exact congrFun hg (.inl (.inr (.inr z)))
    rwa [eq]
  have hp := Ports.sewn e s q names seed pdir p port site ports holes
  have hz := node_installed e s q old names pdir seed portRows binName position src room full site oldRead rfl ep
    hp.attach hp.size (fun i => width (finProdFinEquiv.symm i).2) hp.hole data hT cert cap charge word
  constructor
  · funext z
    have h := Retained.joint_geometry (Frame.initial id) (OAI.Computability.BorderVNP.Packing.Inherited.WorkWords.shape (k := k) (V := V) (n := n) (E := E) (w := w) (A := Seeds) (B := B) (Old := Old) e geom) (node e seed src) x z
    have hx : (Frame.initial id).eval x = x := funext (Frame.initial_eval id x)
    rw [hx,hg] at h
    exact h
  · intro b
    have he (i j) : (assignedColumn b).eval ((f).eval x ∘ Sum.inl) (i,j) =
        (column (node e seed src) b).eval full (i,j) := by
      simp only [assignedColumn,Frame.initial_eval,Function.comp_apply,column,Frame.select_eval]
      exact jointNode_words (k := k) (V := V) (E := E) (w := w) (B := B) (Old := Old) e seed (nextPorts).host (nextPorts).width siteFit geom x i b j
    cases b
    · exact hz.1.of_bits (he · ·)
    · exact hz.2.of_bits (he · ·)

end Packing.Inherited.WorkWords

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

variable {d lev : ℕ} {Bin P : Type} [Fintype Bin] [Fintype P] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K (Cube D) d}
variable (s : Stage m Bin lev child) (q : s.Index e) (old : ∀ i, Site.Programs (child i).pack.layout)
variable (names : ∀ i, (child i).pack.layout.Site ↪ Fin V) (pdir : Directory (s.result e q) V' E)

variable (code : ((Cube D → Deck (lev+1)) × Bin) ↪ Fin n) (port : P ↪ Fin np)
variable (binName : ((Cube D → Deck (lev+1)) × Bin) → ℕ) (position : e.Entry → ℕ)
local notation3 (prettyPrint := false) "next" => s.privatePrograms e q old pdir.sites pdir.cables (Parallel.portRows k port) binName position
local notation3 (prettyPrint := false) "saved" => ((s.result e q).dense pdir.cables).pack.layout
variable (kernel : Frame ((Fin k × Old) ⊕ (((Cube D → Deck (lev+1)) × Bin) × Fin e.count × Fin w)) (SavedPins B V' E w ⊕ Unit))
variable (y : Fin k → WithWidths Old V w → Bool) (room : ∀ t, s.matched t < 2^w)
local notation3 (prettyPrint := false) "guess" => NamedReceipt.word s room q
local notation3 (prettyPrint := false) "x" => Sum.elim (fun z : Fin k × WithWidths Old V w => y z.1 z.2) guess
local notation3 (prettyPrint := false) "prior" => Sum.elim (fun z : Fin k × Old => y z.1 (.inl z.2)) guess
local notation3 (prettyPrint := false) "f" => jointAt (k := k) (V := V) (V' := V') (w := w) (E := E) (B := B) (Old := Old) e code p eq fit kernel

/-- The actual branch in the scheduler's rectangle has the evaluated
geometry and exact numeric fields of its complete installed programs. -/
theorem jointAt_image (site : pdir.sites.trans (finCongr eq).toEmbedding = siteRows e s.input (parallelName names) code)
    (input : ∀ i, Covers (names i) (fun v => (old i v).program.size) (assignedColumn true) (y i))
    (ready : PublicEndpoints.Represents saved pdir.dense.sites pdir.dense.cables pdir.dummy
      (fun z => kernel.eval prior (.inl (.inr (.inr z)))))
    (ports : ∀ i, p.Reads (child i).pack.layout (names i) port)
    (width : ∀ i, p.width i < 2^w) (holes : ∀ i ∉ Set.range port, p.width i = 0)
    (data : ∀ i, RecordData (child i).pack.layout) {C T : ℕ} (hT : 0<T) (cert : s.RecordFactor e C)
    (cap : ∀ i, RecordsWithin (child i) (data i) true T)
    (charge : ∀ i v, (old i v).program.publicNodes ≤ (data i).prior v ∧ (old i v).program.expandedLoad ≤ (data i).payload v)
    (word : 2*(loadMultiplier e*C*k*T) < 2^w) :
    ((fun z => (f).eval x (.inl (.inl z))) = kernel.eval prior ∘ Sum.inl) ∧
      ∀ b, Covers pdir.dense.sites (fun v => if b then (next v).program.size else (next v).program.work)
        (assignedColumn b) ((f).eval x ∘ Sum.inl) := by
  subst V'
  exact joint_image e s q old names pdir code p port binName position fit kernel y room site input ready ports width holes
    data hT cert cap charge word

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkSave
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Crossing Shortening Cover Epoch Epoch.Round PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

variable {D lev V E np : ℕ} {P K : Type} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) lev)
variable (dir : Directory p V E) (names : Directory saved V E) (eq : saved = p.dense dir.cables)

include eq in
/-- Each represented static exterior port still has the same numeric row
and width on the actual saved named state. -/
theorem Ports.Reads.stored (ports : Ports np) (port : P ↪ Fin np) (hn : HEq names dir.dense)
    (h : ports.Reads p.pack.layout dir.sites port) : ports.Reads saved.pack.layout names.sites port := by
  subst saved
  cases eq_of_heq hn
  exact ⟨h.attach,h.size,h.hole⟩

/-- The same tile cap covers the transported true private programs. It
uses the public descriptors and separately charged private work in the
precise finite-port instance of the saved state. -/
theorem bankWithin_stored {fin fin' : Fintype P}
    (programs : @Site.Programs D P fin bits p.pack.layout) (ex : Bool) (bound : ℕ)
    (h : @RecordsWithin D lev P (Cube D) fin _ bits K p (@Site.Programs.bankFields D P fin bits _ programs) ex bound) :
    let installed := carryPrivatePrograms p saved dir.cables eq (fin' := fin') programs
    @RecordsWithin D lev P (Cube D) fin' _ bits K saved (@Site.Programs.bankFields D P fin' bits _ installed) ex bound := by
  cases Subsingleton.elim fin fin'
  subst saved
  intro installed t
  have sorted := @Names.localRecords_denseLayout D E P bits p.pack.layout dir.cables fin ex
    programs.bankFields.prior programs.bankFields.payload (fun v => productAddress lev (p.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (h t)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedNamedPortHeaders
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.WorkWords

open Shortening.Adaptive Diagonal.ExternalSew.RowTrace
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical

variable {P : Type} {np : ℕ} (p : Ports np) (leaf : P ↪ Fin np) (k : ℕ) (V : ℕ → ℕ)

/-- The work compiler and the private tape emitter enumerate identical slots. -/
theorem Ports.nested_table (j : ℕ) :
    (PortTable.mk np leaf p).path k V j =
      ⟨Parallel.nestedCapacity k np j,Parallel.nestedPorts k leaf j,p.nested k V j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [PortTable.path,ih]; rfl

/-- The occupied port widths, hole widths and width-word fits all propagate
through a path of the actual nested private-program rows. -/
theorem Ports.nested_widths {bits : P → ℕ} {w : ℕ}
    (small : (PortTable.mk np leaf p).Widths bits w) (j : ℕ) :
    (PortTable.mk _ (Parallel.nestedPorts k leaf j) (p.nested k V j)).Widths (Shortening.Adaptive.width bits k j) w := by
  rw [← p.nested_table leaf k V]
  exact small.path k V j

open Crossing Epoch Epoch.Round Cover Packing
open scoped BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
variable (S : SiteSchedule e) (start : ℕ)

end Packing.Inherited.WorkWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkNamed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel
open Shortening.PublicEndpoints Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank NamedKernel Physical
open VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D m b k np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
variable {V E : ℕ → ℕ} {w : ℕ} {cap : ℕ → ℕ} {Extra : ℕ → Type u}
variable {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
variable {nodes : ∀ i : Fin b, src.Node last high V E w k i}
variable (r : src.NamedRun last high V E w cap keep hk nodes)

local notation3 (prettyPrint := false) "Seeds" i => Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "Words" j => WithWidths (src.StatePins last high V E w j) (V j) w

local notation3 (prettyPrint := false) "At" j => NamedState.Admissible (src.NamedGood last high V E w cap keep) j
variable (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
variable (rect : ∀ i : Fin b, V (i.val+1)=siteCapacity e (k*V i.val) (Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))))
variable (fits : ∀ i : Fin b, V (i.val+1) ≤ 2^w)

variable (seeds : ∀ i : Fin b, (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1))) → ℕ) (number : e.Entry → ℕ) (bound : ℕ → ℕ)
variable (base : (PortTable.mk np leaf header).Widths bits w) (positive : ∀ i : Fin b, 0 < bound i.val)
variable (growth : ∀ i : Fin b, loadMultiplier e*(src.pattern i).record*k*bound i.val ≤ bound (i.val+1))
variable (word : ∀ i : Fin b, 2*bound (i.val+1) < 2^w)
variable (i : Fin b) (c : Fin k → NamedState.Admissible (src.NamedGood last high V E w cap keep) i.val)
variable (q : (r.program.stage i c).Index e)
variable (old : ∀ j, Site.Programs (c j).val.placed.pack.layout) (y : Fin k → WithWidths (src.StatePins last high V E w i.val) (V i.val) w → Bool)
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "dir" => r.directory i c q

local notation3 (prettyPrint := false) "native" => NamedReceipt.word st (r.fits i c) q
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf i.val
local notation3 (prettyPrint := false) "ids" => Parallel.portRows k port
local notation3 (prettyPrint := false) "tape" => (st).privatePrograms e q old (dir).sites (dir).cables ids (seeds i) number
local notation3 (prettyPrint := false) "result" => r.program.advance i c q
local notation3 (prettyPrint := false) "assign" => Sum.elim (fun z : Fin k × Words i.val => y z.1 z.2)

include base positive growth word in
/-- The raw work node on the true histogram word computes both fields at the
actual second dense save, for the very same private programs as the named geometry. -/
theorem widthNode_read (previous : ∀ j, WidthRead header leaf bound i.val (c j) (old j) (y j)) :
    WidthRead header leaf bound (i.val+1) result
      (r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf seeds) number i c q old)
      ((r.widthNode header rect fits i).eval (assign native) ∘ Sum.inl) := by
  have oldGeo : (fun z : Fin k × src.StatePins last high V E w i.val => y z.1 (.inl z.2)) =
      fun z => (c z.1).val.words z.2 := funext fun z => congrFun (previous z.1).geometry z.2
  have hrows := (r.directorySeed_spec i c q).1
  have hs : (dir).sites.trans (finCongr (rect i)).toEmbedding =
      siteRows e (st).input (parallelName fun j => (c j).val.names.sites) (r.widthSeed i).toEmbedding :=
    DFunLike.ext _ _ fun v => Fin.ext (hrows v)
  have ep := r.geometry_endpoints i c q
  let T := loadMultiplier e*(src.pattern i).record*k*bound i.val
  have capT : 2*T < 2^w := (Nat.mul_le_mul_left 2 (growth i)).trans_lt (word i)
  let data := fun j => (old j).bankFields
  let fields := header.nested k V i.val
  have fieldOK := header.nested_widths leaf k V base i.val
  have prevOK := fun j => (previous j).ports
  have branch := jointAt_image (Old := src.StatePins last high V E w i.val)
    (B := Cover.AddressCircuit.ProductSlots (Fintype.card (Cube D)) (src.asPath.depth last high (i.val+1)+1) ⊕ ↥(src.catalog (i.val+1)))
    e fields (rect i) (fits i) st q old (fun j => (c j).val.names.sites) dir
    (r.widthSeed i).toEmbedding port (seeds i) number (nodes i) y (r.fits i c) hs
    (fun j => (previous j).widths true) (by rw [oldGeo]; exact ep)
    prevOK fieldOK.fit fieldOK.holes data (positive i) (r.installed i c).records
    (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩) capT
  constructor
  · have geom := branch.1
    rw [oldGeo] at geom
    exact geom.trans (r.geometry_words i c q)
  · intro b
    let measure (s : Site) := if b then s.size else s.work
    exact Covers.stored dir (result).val.names (r.stored i c q) (r.saved_names i c q) tape
      (assignedColumn b) _ measure (branch.2 b)
  · let p := (st).result e q
    have hp : (fields.parallel k (V i.val)).Reads p.pack.layout (dir).sites ids := by
      constructor
      · rintro ⟨j,a⟩
        have he := finProdFinEquiv.symm_apply_apply (j,port a)
        change (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).1.val*V i.val +
          fields.host (finProdFinEquiv.symm (finProdFinEquiv (j,port a))).2 = _
        rw [he,(prevOK j).attach a,hrows]
        change j.val*V i.val+_ = _+V i.val*j.val
        ac_rfl
      · exact (header.nested_widths leaf k V base (i.val+1)).live
      · exact (header.nested_widths leaf k V base (i.val+1)).holes
    exact Ports.Reads.stored p (result).val.placed dir (result).val.names (r.stored i c q)
      _ _ (r.saved_names i c q) hp
  · have ht := (st).privatePrograms_bankWithin e q old (dir).sites (dir).cables ids (seeds i) number data
      (r.installed i c).records true (positive i) (fun j => (previous j).capacity) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    have stored := bankWithin_stored (fin' := portFintype (P := P) (k := k) (b := i.val+1)) ((st).result e q) (result).val.placed dir (r.stored i c q)
      tape true T ht
    exact fun t => (stored t).trans (growth i)

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.widthNode_read := @OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.SourcePath.NamedRun.widthNode_read

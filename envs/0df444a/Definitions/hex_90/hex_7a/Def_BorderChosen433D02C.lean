-- Prove2me | Definitions.hex_90.hex_7a.Def_BorderChosen433D02C
-- name    : BorderChosen433D02C
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T18:38:14.606235+00:00
-- url     : https://prove2.me/theorems/907af742-0305-5185-9bbd-d716490904e9
-- title:
--   Bank emission and references to inherited cells
-- statement:
--   The definitions specify the covers, pieces and row names used to assemble an inherited layer. They place the emitted bank, grid walks, geometry references and site offsets in the routing arena. Adapted from OpenAI’s Lean development under Apache 2.0.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/PackedInheritedPieces.lean

import Definitions.hex_db.hex_b1.Def_BorderChosen433D02B

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.BorderVNP.Packing.InheritedHook
end OAI.Computability.BorderVNP.Packing.InheritedHook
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
-- OAI.Computability.BorderVNP.DiagonalNativePacketColumn
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open TeamScales Filter Diagonal.Layout
open scoped BigOperators Classical

/-- Public scratch intervals and the number of saved broadcast bits. -/
structure UnitAddresses where
  /-- Common prefix length. -/
  header : ℕ
  /-- Destination of the common broadcast. -/
  dst : ℕ
  /-- Substituted-column base. -/
  ibase : ℕ
  /-- Live-column base. -/
  hbase : ℕ
  /-- Reference-column base in the gathered advice. -/
  starbase : ℕ
  /-- Processor-literal gather parameters. -/
  advice : AdviceLayout

variable {R r t d link inner n w : ℕ} {Edge : Type}

/-- The advertised operands and disjoint, word-sized physical ranges at a single
team. These conditions do not depend on the exterior assignment or the chosen live pin. -/
structure UnitAddresses.Fitted (a : UnitAddresses) (G : Wiring R r t d link inner n Edge) (u : Fin (R+1))
    (p : ReferencePacket w d) (pub : Arg → Word w) (offset : ℕ) : Prop where
  /-- Broadcast, pin and packet fields in the pinned public arguments. -/
  operands : PacketFrame (G.pinLayout u a.ibase a.hbase a.starbase) (G.transferFrame u a.header a.dst)
    a.advice p.entry.length w (fun _ => 0) (operand pub)
  /-- Physical inputs precede the broadcast frame. -/
  physical : (G.transferFrame u a.header a.dst).Fits w (pub 0).val
  /-- The designated literal position and advice output fit the physical allocation. -/
  gather : a.advice.Fits (G.transferFrame u a.header a.dst) w (pub 0).val
  /-- The 81-word suffix can be decoded into the extended frame. -/
  extended : ExtendedFrame.Fits w (pub 0).val a.advice.dst p.entry.length
  /-- The gather reads the actual prescribed advice position in each literal. -/
  literalOffset : a.advice.offset = offset
  /-- The full encoded packet fits the literal advice-bit gather. -/
  packet : p.bits.length ≤ a.advice.count
  /-- H* begins immediately after the packed words. -/
  reference : a.starbase = a.advice.dst+p.offset
  /-- Broadcast scratch and the reference slice are disjoint. -/
  apart : a.starbase+d ≤ a.dst ∨ a.dst+a.header ≤ a.starbase

variable {m g a : ℕ} {Q Γ : Type} [Fintype Q]

/-- The unit-tag part of one local native value. The tag is read from the genuine
exterior input of the machine before startup. -/
noncomputable def wiredUnitValueWith (physical : UniversalMachine.Program) (eval : Code) (mac : TeamOpcode.Macros w 8)
    (S : SiteData R r 64 32 w a) (pack : Fin (R+1) → ReferencePacket w d)
    (link n e : ℕ) (fit : fitsWith physical 64 32 r w a R link n e)
    (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (u : Fin (R+1)) (args : UnitAddresses) : ℤ :=
  let G := wiringWith physical (withStartup eval).program (S.withPacket pack) d link n e fit
  let f := G.transferFrame u args.header args.dst
  let F := G.processorFields u pin ext args.ibase args.hbase args.starbase
  if readings (processorMemory F w) (f.addr f.partner 0) = 0 then
    nativeValue (processorMachine (withStartup eval) (S.publicWords u) mac
      (S.registers u) F) S.limit.val S.burst.val (n^25)
  else 0

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeModes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool)

/-- Original input image at the team, before the common prefix is copied. -/
noncomputable abbrev modeMemory (u : Fin (R+1)) : Memory w :=
  processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w

/-- Tag read from the team's designated reference partner. -/
noncomputable def modeTag (u : Fin (R+1)) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w := w) G args pin ext u) (f.addr f.partner 0)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoundProfiles
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DirectoryCircuit

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open VPVNP.VerifierNetwork ParseBatchSort BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- All input words of the paid-bank computation, evaluated on the real profile bits. -/
theorem histogram_frames (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A)
      (guess : A → Fin e.count → Fin w → σ),
      ∃ f : Frame σ (A × Option (Fin e.count) × Fin w),
        f.size ≤ (PublicPopulation.frame p code).size + 2 + Fintype.card A * (C*(w+1)^E) ∧
        ∀ {P : Type*} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
          (slot : N.Edge ↪ Fin M) (x : σ → Bool),
          PublicPopulation.Represents p N bin slot code x → (∀ a, count N bin a < 2^w) →
          let j := blocks (Names.denseLayout N slot) (CutCircuit.denseBin N slot bin) perm m
          (∀ a, value (fun i => f.eval x (a,none,i)) = j a) ∧
          (∀ a t i, f.eval x (a,some t,i) = x (guess a t i)) := by
  obtain ⟨C,E,hdir⟩ := PoolCircuit.directory_frames D m hm
  refine ⟨C,E,fun M k w A σ _ _ p code perm guess => ?_⟩
  obtain ⟨dir,hs,he⟩ := hdir w perm
  let pop := PublicPopulation.frame p code
  let result := parallelFrame (Frame.initial (id : σ → σ)) (dir.subst pop)
  let read (z : A × Option (Fin e.count) × Fin w) : σ ⊕ (A × PoolCircuit.LocalWord D × Fin w) :=
    z.2.1.elim (.inr (z.1,.inl 2,z.2.2)) (fun t => .inl (guess z.1 t z.2.2))
  refine ⟨result.select read,?_,?_⟩
  · simp only [Frame.select_size,result,parallelFrame_size,Frame.initial_size,zero_add,Frame.subst_size]
    exact (Nat.add_le_add_left hs _).trans_eq (by dsimp [pop]; omega)
  · intro P bits N bin slot x hx fit j
    let L := Names.denseLayout N slot
    let labels := CutCircuit.denseBin N slot bin
    have hp := PublicPopulation.frame_count p L labels (CutCircuit.denseRows N slot) code x
      (CutCircuit.dense_represents N slot bin p code x hx)
      (fun a => (CutCircuit.dense_count N slot bin a).trans_lt (fit a))
    constructor
    · intro a
      simpa [read,result,Frame.subst_eval,PoolCircuit.localWord,j,L,labels] using
        he L labels (pop.eval x) hp a (.inl 2)
    · intro a t i
      simp [read,result]

end Packing.DirectoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankJoint
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankCircuit Shortening.StaticRows Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Actual number of incident physical bundles in a paid site. -/
noncomputable abbrev bundles (a : Fin e.count) (v : (e.net a).Site) :=
  Fintype.card (PaidBox.Bundle (e.net a) v)

/-- Physical bundle-base references needed at a fixed site. -/
noncomputable def Bases : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => Slice D e.count
  | .inr (.inr ⟨a,v⟩) => Fin (bundles e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Bases e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Bases] <;> infer_instance

/-- The absent field is the site offset, the second absent field is its merged box ID.
A present physical reference supplies the base of a canonical cable. -/
abbrev Location (v : TemplateSite e) := Option (Option (Bases e v))

/-- Counts and concrete physical addresses supplied by earlier public passes. -/
abbrev Raw := Option (Fin e.count) ⊕ Σ v : TemplateSite e, Location e v

/-- Shared, computed header and paid-box pins, together with the original addresses. -/
abbrev Prepared := Header D e.count ⊕ PaidBox.Pin e ⊕ Σ v : TemplateSite e, Location e v

/-- Numeric semantics of each shared preparation pin. -/
noncomputable def word (raw : Raw e → ℕ) : Prepared e → ℕ
  | .inl h => headerWord m (fun i => raw (.inl i)) h
  | .inr (.inl ⟨a,v,h⟩) => PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h
  | .inr (.inr z) => raw (.inr z)

/-- The preparation passes use only the physical origin/terminal bank sizes and the
affine input/staging addresses of a one-copy paid table. -/
def Fits (w : ℕ) (raw : Raw e → ℕ) : Prop :=
  HeaderFits (D := D) m w (fun i => raw (.inl i)) ∧
    ∀ u : PaidBox.Pin e, word e raw (.inr (.inl u)) < 2^w

/-- Evaluate all shared preparation gates from the actual source frame, retaining
the address columns without additional gates. -/
theorem exists_prepare {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Prepared e × Fin w),
      f.size ≤ source.size + 2 + Fintype.card S *
        ((headerNodes D e.count m + PaidBox.nodeBound e) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun r => value (fun j => source.eval x (s,r,j))
        Fits e w raw → ∀ r, value (fun j => f.eval x (s,r,j)) = word e raw r := by
  classical
  let C : Frame (S × Raw e × Fin w) (S × Option (Fin e.count) × Fin w) :=
    Frame.initial (fun i => (i.1,.inl i.2.1,i.2.2))
  let P : Frame (S × Raw e × Fin w) (S × Fin e.count × Fin w) :=
    Frame.initial (fun i => (i.1,.inl (some i.2.1),i.2.2))
  let L : Frame (S × Raw e × Fin w) (S × (Σ v : TemplateSite e, Location e v) × Fin w) :=
    Frame.initial (fun i => (i.1,.inr i.2.1,i.2.2))
  obtain ⟨head,hh,he⟩ := exists_headerFrame D e.count m w C
  obtain ⟨paid,hp,pe⟩ := PaidBox.exists_frame e w P
  let joined := Crossing.parallelFrame head (Crossing.parallelFrame paid L)
  let select (i : S × Prepared e × Fin w) := match i.2.1 with
    | .inl h => Sum.inl (i.1,h,i.2.2)
    | .inr (.inl p) => Sum.inr (Sum.inl (i.1,p,i.2.2))
    | .inr (.inr l) => Sum.inr (Sum.inr (i.1,l,i.2.2))
  refine ⟨(joined.select select).subst source, ?_, ?_⟩
  · simp only [Frame.subst_size,Frame.select_size,joined,Crossing.parallelFrame_size,L,Frame.initial_size,add_zero]
    simp only [C,P,Frame.initial_size,zero_add] at hh hp
    rw [Nat.add_mul,Nat.mul_add]
    omega
  · intro x s raw hfit r
    let input := source.eval x
    have hraw : (fun i => value (fun j => C.eval input (s,i,j))) = (fun i => raw (.inl i)) := by
      funext i
      simp [C,input,raw]
    rcases r with h | u | v
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inl h,j)) =
          (fun j => head.eval input (s,h,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have h := he input s (hraw.symm ▸ hfit.1) h
      rw [hraw] at h
      exact h
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inr (.inl u),j)) =
          (fun j => paid.eval input (s,u,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have hpin : value (fun j => P.eval input (s,u.1,j)) = raw (.inl (some u.1)) := by simp [P,input,raw]
      have h := pe input s u
      dsimp only at h
      rw [hpin] at h
      exact h (hfit.2 u)
    · simp [joined,select,L,word,raw]

/-- Operand type of a physical site's sparse packet. -/
noncomputable def Operands : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => BankPacket.SiteInput D e.count
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.Input (bundles e a v) (PaidBox.arity e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Operands e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Operands] <;> infer_instance

/-- Static word tape shape selected by the actual site tag of a paid seed bank. -/
noncomputable def rows (first : Fin D × Bool) : (v : TemplateSite e) → List (BankPacket.RecordCode (Operands e v))
  | .inl _ => BankPacket.origin m first
  | .inr (.inl _) => BankPacket.terminal m
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.rows (PaidBox.widths (e.net a) v)

def profilePin (v : TemplateSite e) (p : Slice D e.count → Bases e v) :
    BankPacket.SiteInput D e.count → Prepared e
  | none => .inr (.inr ⟨v,none⟩)
  | some (.inl h) => .inl h
  | some (.inr b) => .inr (.inr ⟨v,some (some (p b))⟩)

/-- Input pin wiring of the particular site template. It involves no query or search
over a histogram branch. -/
noncomputable def pin : (v : TemplateSite e) → Operands e v → Prepared e
  | .inl u => profilePin e (.inl u) id
  | .inr (.inl u) => profilePin e (.inr (.inl u)) id
  | .inr (.inr ⟨a,v⟩) => fun i => match i with
    | .inl _ => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),none⟩)
    | .inr (.inl _) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some none⟩)
    | .inr (.inr (.inl h)) => .inr (.inl ⟨a,v,h⟩)
    | .inr (.inr (.inr z)) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some (some z)⟩)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open CellSparse Word Crossing Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One actual packet word of one fixed seed site. -/
noncomputable abbrev Output := Σ v : TemplateSite e, Fin (BankPacket.tape (rows e first v)).length

/-- Arithmetic expression for an emitted packet word. -/
noncomputable def expr (z : Output e first) : WidthExpr (Operands e z.1) :=
  (BankPacket.tape (rows e first z.1))[z.2]

/-- Number of arithmetic expression nodes of the final serialization phase. -/
noncomputable def nodes := ∑ z : Output e first, (expr e first z).nodes

/-- The actual merged-ID, relocated records of a single seed site at these public fields. -/
noncomputable def emitted (raw : Raw e → ℕ) (v : TemplateSite e) : List Record :=
  (rows e first v).map (BankPacket.RecordCode.read (fun i => word e raw (pin e v i)))

/-- The tagged numerical word is exactly its word in the serialized sparse record list. -/
theorem expr_packet (raw : Raw e → ℕ) (z : Output e first) :
    (expr e first z).eval (fun i => word e raw (pin e z.1 i)) =
      (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  unfold emitted
  rw [← BankPacket.tape_eval]
  simp [expr]

/-- One shared Boolean circuit produces every flat tagged packet word at every
paid seed site. The input consists of the matched size and guessed histogram
together with the earlier pass's concrete address columns. -/
theorem exists_packetFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ source.size + 3 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun i => value (fun j => source.eval x (s,i,j))
        Fits e w raw → ∀ z : Output e first,
          (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  classical
  obtain ⟨pre,hpre,pe⟩ := exists_prepare e w source
  let leaf (t : S × Output e first) := ((expr e first t.2).frame w).subst
    (Frame.initial (fun i : Operands e t.2.1 × Fin w => (t.1,pin e t.2.1 i.1,i.2)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames leaf
  let select (i : S × Output e first × Fin w) : Σ _ : S × Output e first, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select select).subst pre, ?_, ?_⟩
  · have hl (t : S × Output e first) : (leaf t).size ≤ (expr e first t.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expr e first t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have htotal : (∑ i : S × Output e first, (expr e first i.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (nodes e first * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        nodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size,Nat.add_mul,Nat.mul_add] at hpre ⊢
    omega
  · intro x s raw hfit z hword
    let input := fun i : Operands e z.1 × Fin w => pre.eval x (s,pin e z.1 i.1,i.2)
    have hinput : (fun i => value (fun j => input (i,j))) = (fun i => word e raw (pin e z.1 i)) :=
      funext fun i => pe x s hfit (pin e z.1 i)
    have hvalue : (fun j => ((joint.select select).subst pre).eval x (s,z,j)) =
        ((expr e first z).frame w).eval input := by
      funext j
      simp [select,he,leaf,input]
      congr 1
      funext k
      simp
    have hsafe : (expr e first z).Fits w (fun i => value (fun j => input (i,j))) := hinput.symm ▸ hword
    rw [hvalue,(expr e first z).frame_value w input hsafe,hinput,expr_packet]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankReferences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

noncomputable def paidReference (a : Fin e.count) (v : (e.net a).Site) :
    PaidBox.Bundle (e.net a) v → Option (TemplateEdge e × Bool)
  | .inl z => some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
  | .inr u => some (.inr (.inl (a,u.val)),false)

/-- Canonical cable and end required by one physical site input. False selects
the destination end, true the source. Unused rectangular pins carry zero. -/
noncomputable def reference : (v : TemplateSite e) → Bases e v → Option (TemplateEdge e × Bool)
  | .inl _, .inl u => some (.inl u,true)
  | .inl _, .inr _ => none
  | .inr (.inl u), .inr (.inl _) => some (.inl u,false)
  | .inr (.inl u), .inr (.inr (.inr a)) => some (.inr (.inl (a,u)),true)
  | .inr (.inl _), _ => none
  | .inr (.inr ⟨a,v⟩), r =>
    paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r)

/-- Every physical reference picks an actual endpoint at its own template site. -/
theorem reference_at (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    (if source then templateSrc e u else templateDst e u) = v := by
  rcases v with o | z | ⟨a,v⟩
  · rcases o with ⟨⟩
    rcases r with s | r
    · cases h; rfl
    · cases h
  · rcases r with s | (_ | _ | t)
    · cases h
    · cases h; rfl
    · cases h
    · cases h; rfl
  · change paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r) = _ at h
    generalize hz : (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r = z at h
    cases z with
    | inl z =>
      change some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v)) = some (u,source) at h
      cases h
      by_cases hs : (e.net a).src z.val = v
      · simp [hs,templateSrc]
      · have hd := z.property.resolve_left hs
        simp [hs,hd,templateDst]
    | inr z =>
      change some (.inr (.inl (a,z.val)),false) = some (u,source) at h
      cases h
      simp [templateDst,z.property]

/-- Absolute site slot in the bank rectangle, independent of the input pack. -/
noncomputable def siteSlot {n : ℕ} (old : ℕ) (seed : Fin n) (v : TemplateSite e) :
    Fin (siteCapacity e old n) :=
  finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateSite e) v)))

/-- Absolute edge slot after the two hook rectangles and the retained-band rectangle. -/
noncomputable def edgeSlot {n : ℕ} (old : ℕ) (seed : Fin n) (u : TemplateEdge e) :
    Fin (edgeCapacity e old n) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateEdge e) u)))))

/-- The slot queried for a selector, feeder or internal cable is its true physical
row in every branch, regardless of the count vector. -/
theorem edgeSlot_actual [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {k n : ℕ} (old : p.layout.Edge ↪ Fin k) (seed : A ↪ Fin n) (a : A) (u : TemplateEdge e) :
    edgeSlot e k (seed a) u = outputRows e p bin perm positive first q old seed (.inr (.inr ⟨a,u⟩)) := rfl

/-- The actual owner site of the selected end of the sewn edge. -/
theorem reference_site [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (a : A) (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    let L := (output e p bin perm positive first q).layout
    let edge : L.Edge := .inr (.inr ⟨a,u⟩)
    (if source then L.src edge else L.dst edge) = .inr ⟨a,v⟩ := by
  have he := reference_at e v r u source h
  have hf := bank_fields e p bin perm positive first q a u
  cases source
  · change templateDst e u = v at he
    exact hf.2.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)
  · change templateSrc e u = v at he
    exact hf.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankEmitBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Word Crossing Shortening Shortening.StaticRows Shortening.CombiningStep Shortening.SeedIntervals
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

def coefficient {I : Type*} : WidthExpr I → ℕ
  | .const n => n + 1
  | .field _ => 1
  | .binary _ a b => coefficient a + coefficient b

theorem op_bound (op : Op) (a b : ℕ) : op.apply a b ≤ a+b := by
  cases op <;> simp [Op.apply]
  omega

theorem eval_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B : ℕ) (h : ∀ i, x i ≤ B) :
    e.eval x ≤ coefficient e * (B+1) := by
  induction e with
  | field i => simpa only [WidthExpr.eval,coefficient,one_mul] using (h i).trans (Nat.le_succ B)
  | const n =>
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
  | binary op a b ia ib =>
    exact (op_bound _ _ _).trans ((Nat.add_le_add ia ib).trans_eq (Nat.add_mul _ _ _).symm)

theorem fits_bound {I : Type*} (e : WidthExpr I) (x : I → ℕ) (B w : ℕ) (h : ∀ i, x i ≤ B)
    (room : coefficient e * (B+1) < 2^w) : e.Fits w x := by
  induction e with
  | field i => exact (eval_bound (.field i) x B h).trans_lt room
  | const n => exact (eval_bound (.const n) x B h).trans_lt room
  | binary op a b ia ib =>
    change (coefficient a + coefficient b)*(B+1) < 2^w at room
    rw [Nat.add_mul] at room
    exact ⟨ia (by omega),ib (by omega),(eval_bound (.binary op a b) x B h).trans_lt
      (by simpa only [coefficient,Nat.add_mul] using room)⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- Static coefficient sufficient for all intermediate addresses of every seed site. -/
noncomputable def addressCoefficient : ℕ := 1 + ∑ z : Output e first, coefficient (expr e first z)

/-- Simultaneous output width sufficiency from one bound on the prepared public values. -/
theorem fits_all {w B : ℕ} (raw : Raw e → ℕ) (h : ∀ r, word e raw r ≤ B)
    (room : addressCoefficient e first * (B+1) < 2^w) (z : Output e first) :
    (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  have hz : coefficient (expr e first z) ≤ addressCoefficient e first :=
    (Finset.single_le_sum (f := fun t => coefficient (expr e first t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)).trans (Nat.le_add_left _ _)
  exact fits_bound _ _ B w (fun _ => h _) ((Nat.mul_le_mul_right _ hz).trans_lt room)

/-- A genuine physical branch supplies all the arithmetic fit obligations, with
location fields bounded by the cell's actual finite bank and directory sizes. -/
theorem fits_physical [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm) {T : Type*} (hm : 0 < m)
    (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : ∀ t, localRecords (output e p bin perm positive first q).layout true
      (Sum.elim prior (fun _ => 0))
      (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
      (fun v => tile v = t) ≤ M)
    (s : S) {w addressMax : ℕ} (raw : Raw e → ℕ)
    (counts : ∀ i, raw (.inl i) = i.elim (blocks p.layout bin perm m s) (q s).val)
    (loc : ∀ z, raw (.inr z) ≤ addressMax)
    (room : addressCoefficient e first * (max (BankCharges.bound e * M) addressMax + 1) < 2^w) :
    Fits e w raw ∧ ∀ z : Output e first, (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) := by
  let j := blocks p.layout bin perm m s
  let p' := (q s).val
  let B := max (BankCharges.bound e * M) addressMax
  have hcounts : (fun i => raw (.inl i)) = (fun i => i.elim j p') := funext counts
  obtain ⟨hh,hb⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap s
  have hhead : ∀ r, word e raw r ≤ B := by
    intro r
    rcases r with h | ⟨a,v,h⟩ | z
    · change BankCircuit.headerWord m (fun i => raw (.inl i)) h ≤ B
      rw [hcounts]
      exact (hh h).trans (le_max_left _ _)
    · change PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h ≤ B
      rw [counts]; exact (hb a v h).trans (le_max_left _ _)
    · exact (loc z).trans (le_max_right _ _)
  have hpos : 0 < addressCoefficient e first := by unfold addressCoefficient; omega
  have hsmall : B < 2^w := (Nat.le_succ B).trans_lt ((Nat.le_mul_of_pos_left _ hpos).trans_lt room)
  refine ⟨⟨?_, fun u => (hhead (.inr (.inl u))).trans_lt hsmall⟩,fits_all e first raw hhead room⟩
  rw [hcounts]
  have site (v : TemplateSite e) : BankCharges.volume e j p' v ≤ B :=
    (Nat.le_add_left _ _).trans ((BankCharges.site_le e p bin perm positive first q tile prior payload M cap s v).trans
      (le_max_left _ _))
  exact BankCircuit.headerFits_of_capacity m w j p' (profileCounts_total e _ q s)
    ((site (.inl ())).trans_lt hsmall) ((site (.inr (.inl first))).trans_lt hsmall)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWalks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.WalkLayout

open BorderVNP.Crossing BorderVNP.Shortening Finset SimpleGraph
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G : Type} (graph : SimpleGraph G) (place : N.Site → G)
variable (walk : ∀ e : N.Edge, graph.Walk (place (N.src e)) (place (N.dst e)))
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- One inserted equality box for every ordered vertex in the physical route. -/
abbrev routes : N.WireRoutes where
  interior e := (walk e).length + 1
  place e i := position ((walk e).getVert i.val)

/-- Old sites retain their placement. Equality sites are placed at the visited tiles. -/
abbrev cells : (N.subdivide (routes N graph place walk position)).Site → G :=
  Sum.elim place (fun p => (walk p.1).getVert p.2.val)

/-- Each vertex is counted with its multiplicity in the ordered walk. -/
theorem sum_vertex_hits {s t : G} (w : graph.Walk s t) (g : G) :
    (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) = w.support.count g := by
  induction w with
  | @nil u =>
    change (∑ _ : Fin 1, if u = g then 1 else 0) = [u].count g
    rw [Fin.sum_univ_one]
    by_cases hu : u = g <;> simp [hu]
  | @cons x y z h w ih =>
    rw [Walk.length_cons, Fin.sum_univ_succ]
    change (if x = g then 1 else 0) + (∑ i : Fin (w.length+1), if w.getVert i.val = g then 1 else 0) =
      (x :: w.support).count g
    rw [ih,List.count_cons,add_comm]
    simp

/-- At a fixed cell, the crossing load omits all same-cell wires. -/
theorem crossing_eq {C : Type} (c : N.Site → C) (v : C) :
    N.crossingLoad c v =
      ∑ e, if c (N.src e) ≠ c (N.dst e) then
        if c (N.src e) = v then N.width e else 0 else 0 := by
  unfold Network.crossingLoad
  symm
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

abbrev hopSrc (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i⟩)

abbrev hopDst (e : N.Edge) (i : Fin ((walk e).length+2)) :=
  cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i⟩)

theorem src_zero (e : N.Edge) : hopSrc N graph place walk position e 0 = place (N.src e) :=
  rfl

theorem src_succ (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopSrc N graph place walk position e i.succ = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src ⟨e,i.succ⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.cases_succ]

theorem dst_cast (e : N.Edge) (i : Fin ((walk e).length+1)) :
    hopDst N graph place walk position e i.castSucc = (walk e).getVert i.val := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,i.castSucc⟩) =
    cells N graph place walk position (.inr ⟨e,i⟩)
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_castSucc]

theorem dst_last (e : N.Edge) :
    hopDst N graph place walk position e (Fin.last ((walk e).length+1)) = place (N.dst e) := by
  change cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst ⟨e,(Fin.last ((walk e).length+1))⟩) =
    cells N graph place walk position (.inl (N.dst e))
  apply congrArg
  simp only [Network.subdivide, Fin.lastCases_last]

theorem dst_zero (e : N.Edge) : hopDst N graph place walk position e 0 = place (N.src e) :=
  (dst_cast N graph place walk position e 0).trans (walk e).getVert_zero

/-- The outgoing cross-cell width is at most the width-weighted number of actual visits. -/
theorem crossingLoad_le (g : G) :
    (N.subdivide (routes N graph place walk position)).crossingLoad
      (cells N graph place walk position) g ≤ ∑ e, N.width e * (walk e).support.count g := by
  rw [crossing_eq]
  erw [Fintype.sum_sigma]
  apply sum_le_sum
  intro e _
  rw [← sum_vertex_hits graph, mul_sum]
  change (∑ i : Fin ((walk e).length+2), if hopSrc N graph place walk position e i ≠
    hopDst N graph place walk position e i then if hopSrc N graph place walk position e i = g then N.width e else 0
    else 0) ≤ _
  rw [Fin.sum_univ_succ, src_zero, dst_zero]
  simp only [ne_self_iff_false,ite_false,zero_add,src_succ]
  apply sum_le_sum
  intro i _
  by_cases hv : (walk e).getVert i.val = g <;> simp [hv]
  split <;> omega

/-- Every actual crossing hop is one edge of the host graph. -/
theorem adjacent (e : (N.subdivide (routes N graph place walk position)).CrossingEdge
    (cells N graph place walk position)) :
    graph.Adj (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).src e.val))
      (cells N graph place walk position ((N.subdivide (routes N graph place walk position)).dst e.val)) := by
  rcases e with ⟨⟨e,i⟩,hc⟩
  change hopSrc N graph place walk position e i ≠ hopDst N graph place walk position e i at hc
  change graph.Adj (hopSrc N graph place walk position e i) (hopDst N graph place walk position e i)
  revert hc
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [src_zero,dst_zero]; simp
  · rw [src_succ]
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, dst_last, Fin.val_last, Walk.getVert_length]
      simp
    · rw [Fin.succ_castSucc, dst_cast]
      intro _
      exact (walk e).adj_getVert_succ k.isLt

end Packing.WalkLayout

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxBinding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open BankPacket BankPacket.Paid PaidBox CellSparse Crossing.CellBox

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- The complete actual operands of the merged paid-site emitter. -/
def fields : Input n (∑ r,w r) → ℕ :=
  Sum.elim (fun _ => off) (Sum.elim (fun _ => id) (Sum.elim (PaidBox.header w copies) physical))

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxMerged
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

open BankPacket BankPacket.Paid PaidBox Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- A site's record segment resolved against the full cell's private box list. -/
def fragment (boxes : List (List Factor)) : Directory :=
  ⟨boxes,(rows w).map (RecordCode.read (fields w copies off id physical)),[]⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
  (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankBoxPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Crossing.CellBox PaidBox CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals

open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (s : A) (a : Fin e.count) (v : (e.net a).Site)

/-- The sewn site's name in the actual combining-step output. -/
def site : (G e p bin perm positive first q).Site := .inr ⟨s,.inr (.inr ⟨a,v⟩)⟩

/-- Incidence of a physical internal term cable or feeder at this bank site. -/
def cable (r : PaidBox.Bundle (e.net a) v) :
    {u : (G e p bin perm positive first q).Edge // (G e p bin perm positive first q).src u =
      site e p bin perm positive first q s a v ∨ (G e p bin perm positive first q).dst u =
        site e p bin perm positive first q s a v} := by
  rcases r with ⟨u,hu⟩ | ⟨u,hu⟩
  · refine ⟨.inr (.inr ⟨s,.inr (.inr ⟨a,u⟩)⟩), hu.imp ?_ ?_⟩ <;> exact congrArg (site e p bin perm positive first q s a)
  · exact ⟨.inr (.inr ⟨s,.inr (.inl (a,u))⟩),Or.inr (congrArg (site e p bin perm positive first q s a) hu)⟩

omit [Fintype P] in
theorem cable_width (r : PaidBox.Bundle (e.net a) v) :
    (G e p bin perm positive first q).width (cable e p bin perm positive first q s a v r).val =
      (q s).val a * OAI.Computability.BorderVNP.Packing.PaidBox.bundleWidth (e.net a) v r := by cases r <;> rfl

/-- The actual profile-internal cable words as a restriction of the complete sewn assignment. -/
def profileWires (y : (G e p bin perm positive first q).Assignment) :
    (e.profile (blocks p.layout bin perm m s) (q s).val).Assignment :=
  fun u => y (.inr (.inr ⟨s,u⟩))

def oneLane (r : PaidBox.Bundle (e.net a) v) (k : Fin (OAI.Computability.BorderVNP.Packing.PaidBox.bundleWidth (e.net a) v r)) :
    Lane (e.net a) v := Equiv.sumSigmaDistrib (fun r => Fin (OAI.Computability.BorderVNP.Packing.PaidBox.bundleWidth (e.net a) v r)) ⟨r,k⟩

omit [NeZero D] in
theorem orderedLane (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)))
    (k : Fin (widths (e.net a) v r)) :
    (laneOrder (e.net a) v).symm (finSigmaFinEquiv ⟨r,k⟩) =
      oneLane e a v ((Fintype.equivFin _).symm r) k := by
  let read (z : Σ t, Fin (widths (e.net a) v t)) := oneLane e a v ((Fintype.equivFin _).symm z.1) z.2
  exact congrArg read ((finSigmaFinEquiv (n := widths (e.net a) v)).symm_apply_apply ⟨r,k⟩)

omit [Fintype P] in
theorem readLane (y : (G e p bin perm positive first q).Assignment) (i : Fin ((q s).val a))
    (r : PaidBox.Bundle (e.net a) v) (k : Fin (OAI.Computability.BorderVNP.Packing.PaidBox.bundleWidth (e.net a) v r)) :
    y (cable e p bin perm positive first q s a v r).val
      (Fin.cast (cable_width e p bin perm positive first q s a v r).symm (finProdFinEquiv (i,k))) =
    bankLanes e.net antipodalPosition (fun u => by obtain ⟨i,b⟩ := u; cases b <;> simp [antipodalPosition])
      (q s).val (profileWires e p bin perm positive first q s y) a v i (oneLane e a v r k) := by
  cases r <;> rfl

variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
  {edges ports sites : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin edges)
  (portID : P ↪ Fin ports) (aux : (G e p bin perm positive first q).Site → ℕ)

abbrev V := site e p bin perm positive first q s a v
abbrev c := cell (V e p bin perm positive first q s a v)

/-- Canonical cable-base column for the site's frozen public packet. -/
noncomputable def bases (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  CellAddresses.wireBase (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)
    edgeID portID aux ⟨V e p bin perm positive first q s a v,rfl⟩
      (cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))








variable (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
  (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
  (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)





variable (siteID : (G e p bin perm positive first q).Site ↪ Fin sites) (id : ℕ) (boxes : List (List Factor))



end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- A source ordinal accompanied by its cell tag and count of preceding local words.
The inverse stable sorting permutation sends this ordinal to the corresponding offset
in the cell's compact word interval. -/
structure Position (raw : List (Fin C × ℕ)) (c : Fin C) (prior : ℕ) where
  /-- Global ordinal in the unsorted public stream. -/
  ordinal : Fin raw.length
  /-- The row is routed to the stated cell. -/
  owner : raw[ordinal.val].1 = c
  /-- Earlier words of this cell count its local offset. -/
  rank : (select c (raw.take ordinal.val)).length = prior

/-- A public chunk, with the first and last word of its local interval selected
by their original source ordinals. -/
structure Span (raw : List (Fin C × ℕ)) (c : Fin C) (prior size : ℕ) where
  /-- First word at local offset `prior`. -/
  first : Position raw c prior
  /-- Last word at local offset `prior+size-1`. -/
  last : Position raw c (prior+size-1)

/-- Index one word of a contiguous raw group. Its local index adds the count of
earlier words with the same cell tag. -/
def position {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (i : Fin xs.length) : Position raw c ((select c pre).length+i.val) := by
  subst raw
  have ht : (tag c xs).length = xs.length := by simp [tag]
  let k : Fin (pre++tag c xs++post).length := ⟨pre.length+i.val,by simp only [List.length_append,ht]; have := i.isLt; omega⟩
  refine ⟨k,?_,?_⟩
  · have bound : pre.length+i.val < (pre++tag c xs).length := by
      simp only [List.length_append,ht]; have := i.isLt; omega
    change (((pre++tag c xs)++post)[pre.length+i.val]'(by simp only [List.length_append,ht]; have := i.isLt; omega)).1 = c
    simp only [List.getElem_append_left bound,List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    simp [tag]
  · have upper : pre.length+i.val ≤ (pre++tag c xs).length := by simp only [List.length_append,ht]; have := i.isLt; omega
    have eq : (pre++tag c xs++post).take (pre.length+i.val) = pre++tag c (xs.take i.val) := by
      rw [List.take_append_of_le_length upper,List.take_append]
      simp [tag]
    change (select c ((pre++tag c xs++post).take (pre.length+i.val))).length = _
    rw [eq,select_append,select_tag]
    simp

/-- The two stable source ordinals for any nonempty contiguous public group. -/
def span {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post)
    (nonempty : 0 < xs.length) : Span raw c (select c pre).length xs.length := by
  refine ⟨?_,?_⟩
  · simpa only [Nat.add_zero] using position c pre xs post split ⟨0,nonempty⟩
  · have eq : (select c pre).length+(xs.length-1) = (select c pre).length+xs.length-1 := by omega
    simpa only [eq] using position c pre xs post split ⟨xs.length-1,by omega⟩

/-- All site blocks preceding and following a selected original source index. -/
theorem siteRows_split (owner : S → Fin C) (emit : S → List ℕ) (ss : List S) (i : Fin ss.length) :
    siteRows owner emit ss = siteRows owner emit (ss.take i.val) ++
      tag (owner ss[i.val]) (emit ss[i.val]) ++ siteRows owner emit (ss.drop (i.val+1)) := by
  have h := congrArg (siteRows owner emit) (List.take_append_drop i.val ss)
  rw [List.drop_eq_getElem_cons i.isLt] at h
  simpa only [siteRows,List.flatMap_append,List.flatMap_cons,List.append_assoc] using h.symm

theorem finRange_split (emit : Fin C → List ℕ) (c : Fin C) :
    cellRows emit = siteRows id emit ((List.finRange C).take c.val) ++ tag c (emit c) ++
      siteRows id emit ((List.finRange C).drop (c.val+1)) := by
  simpa [cellRows] using siteRows_split id emit (List.finRange C) ⟨c.val,by simp⟩

/-- Earlier scalar sections of other cells have zero contribution to this cell. -/
theorem cell_prefix_empty (emit : Fin C → List ℕ) (c : Fin C) :
    select c (siteRows id emit ((List.finRange C).take c.val)) = [] := by
  rw [select_sites]
  have eq : owned c id ((List.finRange C).take c.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [id_eq,decide_eq_true_eq]
    obtain ⟨j,hj,he⟩ := List.getElem_of_mem hx
    have less : j < c.val := by simpa [List.length_take,Nat.min_eq_left c.isLt.le] using hj
    have val : x.val = j := by rw [←he]; simp
    exact fun same => less.ne (val.symm.trans (congrArg Fin.val same))
  rw [eq]; rfl

/-- Positions of the two initial words, independent of all original box lengths. -/
def Directory.headerSpan (D : Directory S Orig C) (c : Fin C) : Span D.words c 0 2 := by
  let emit := fun a : Fin C => [D.privateWires a,(D.cellBoxes a).length]
  let pre := siteRows id emit ((List.finRange C).take c.val)
  let post := siteRows id emit ((List.finRange C).drop (c.val+1)) ++ D.boxRows ++ D.counts ++ D.recordRows ++ D.reportRows
  have split : D.words = pre++tag c (emit c)++post := by
    simp only [Directory.words,Directory.headers,finRange_split emit c,pre,post,emit,List.append_assoc]
  have empty : (select c pre).length = 0 := by rw [cell_prefix_empty]; rfl
  exact empty ▸ span c pre (emit c) post split (by simp [emit])

/-- The source ordinal of a known box is obtained by summing only the public words
of earlier source sites and earlier boxes of this site. Original opaque boxes emit zero
public words and are addressed directly at their delivery slot. -/
def Directory.boxSpan (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (publicBox : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    let c := D.owner D.sites[i.val]
    let pre := D.headers ++ siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.take i.val) ++
      tag c (boxWords ((D.boxes D.sites[i.val]).take j.val))
    Span D.words c (select c pre).length (fieldList factor fs).length := by
  intro c pre
  let boxes := D.boxes D.sites[i.val]
  let xs := fieldList factor fs
  let post := tag c (boxWords (boxes.drop (j.val+1))) ++
    siteRows D.owner (fun s => boxWords (D.boxes s)) (D.sites.drop (i.val+1)) ++ D.counts ++ D.recordRows ++ D.reportRows
  have bs : boxWords boxes = boxWords (boxes.take j.val) ++ xs ++ boxWords (boxes.drop (j.val+1)) := by
    conv_lhs => rw [←List.take_append_drop j.val boxes,List.drop_eq_getElem_cons j.isLt]
    rw [show boxes[j.val] = Sum.inl fs from publicBox]
    simp [boxWords,boxPart,CellSparse.Packet.Source.Part.publicBuffer,xs,boxes,List.append_assoc]
  have split : D.words = pre++tag c xs++post := by
    rw [Directory.words,Directory.boxRows,siteRows_split _ _ _ i,bs]
    simp [pre,post,tag,c,boxes,List.append_assoc]
  exact span c pre xs post split (by simp [xs,fieldList])

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometrySiteTail
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet

variable {C : ℕ} {S Orig : Type}

/-- Local offset of the record count after the two header words and all public boxes. -/
def Directory.tailStart (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (select c (D.headers++D.boxRows)).length

/-- Length of the final public chunk (merged sparse records and report vectors). -/
def Directory.tailSize (D : Directory S Orig C) (c : Fin C) : ℕ :=
  (fieldList record (D.cellRecords c) ++ fieldList vector (D.reports c)).length

/-- The first word of the final public chunk is the cell's row count, and the
last is the final word of its nonempty report section. These are global ordinals
in different sections, but all intervening words of other cells are skipped by
the stable geometry sort. -/
def Directory.tailSpan (D : Directory S Orig C) (c : Fin C) :
    Span D.words c (D.tailStart c) (D.tailSize c) := by
  let counts := fun a : Fin C => [(D.cellRecords a).length]
  let reports := fun a : Fin C => fieldList vector (D.reports a)
  let preCount := D.headers ++ D.boxRows ++ siteRows id counts ((List.finRange C).take c.val)
  let postCount := siteRows id counts ((List.finRange C).drop (c.val+1)) ++ D.recordRows ++ D.reportRows
  let preReport := D.headers ++ D.boxRows ++ D.counts ++ D.recordRows ++
    siteRows id reports ((List.finRange C).take c.val)
  let postReport := siteRows id reports ((List.finRange C).drop (c.val+1))
  have hc : D.words = preCount++tag c (counts c)++postCount := by
    simp only [Directory.words,Directory.counts,finRange_split counts c,preCount,postCount,counts,List.append_assoc]
  have hr : D.words = preReport++tag c (reports c)++postReport := by
    simp only [Directory.words,Directory.reportRows,finRange_split reports c,preReport,postReport,reports,List.append_assoc]
  have cspan := span c preCount (counts c) postCount hc (by simp [counts])
  have rspan := span c preReport (reports c) postReport hr (by simp [reports,fieldList])
  have before : (select c preCount).length = D.tailStart c := by
    simp [preCount,Directory.tailStart,cell_prefix_empty]
  have records : select c D.recordRows = (D.cellRecords c).flatMap record := by
    simp [Directory.recordRows,Directory.cellRecords,select_sites,List.flatMap_assoc]
  have last : (select c preReport).length+(reports c).length-1 = D.tailStart c+D.tailSize c-1 := by
    simp only [preReport,select_append,cell_prefix_empty,List.append_nil,Directory.counts,select_cells,
      records,reports,Directory.tailStart,Directory.tailSize,List.length_append,List.length_nil,fieldList,List.length_cons]
    omega
  exact ⟨before ▸ cspan.first,last ▸ rspan.last⟩

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedRowModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamTapeHandoff TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (leaves mem_leaves_iff)
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
/-- The parsed site context uses the ordinary physical port layout widened by the trusted timer tape. -/
abbrev Site (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) (n d e w : ℕ) :=
  Processor.Row.Context P (fun j => extend (lib j) (mark j)) n d e w

variable (X : Site P lib mark n d e w)

/-- The genuine unmasked sorter terminal, including valid zero-weight rows. -/
def Checked (q : Label P Q m g) (sg : Option Bool) : Prop :=
  ∃ z, q = .site (.sort sg (some z)) ∧ TeamTapeInputRoute.Verify.processor.body.code z = .halt true

/-- The physical prelude and whole row start at the bank with its trusted native template.
The enclosing source clock has already charged its generation. -/
def Model (bits : List Bool) (sg : Option Bool) (pass : Prop) (T : ℕ) : Prop :=
  ∃ t < T, ∃ q out b, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) out ∧ code P lib mark q = .halt b ∧
    (b = true ↔ pass ∧ sg.isSome = true) ∧
    (∀ z, Checked q z ↔ pass ∧ z = sg) ∧ (b = true → negative P q = sg.getD false)

/-- The clock envelope includes the actual timed reset cost for each call. -/
noncomputable def budget (N : ℕ) (es : List (TeamRAM.Event w)) : ℕ :=
  X.cost (TimedBudget.body m g (TimedBudget.meterCoefficient m g) N es) es

/-- A chronological row with the genuine metered native semantics. -/
abbrev Endpoint (N : ℕ) (es : List (TeamRAM.Event w)) (out : Frame w r) : Prop :=
  EndpointRow P X.pub (fun j => (lib j).timedEval (mark j) N) X.block X.limit X.cap X.frame es out

/-- A row certifies the exact branch string after validating its transmitted
frame and all occupied sorter lanes. -/
def certified (N : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ es out, Endpoint X N es out ∧ X.guard out = true ∧ X.sorted es ∧ bits = chunkBits es ∧ chunkSign (some false) es = sg

/-- All accepted timed rows reach their exact physical terminal. -/
def forward (N : ℕ) : Prop := ∀ es out, Endpoint X N es out →
  Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- Every physical supply gives a rejected row or the checked run of a timed native endpoint. -/
def supplied (N : ℕ) : Prop := ∀ u : Supply,
  (∃ bits sg T, Prefix u bits ∧ Model X bits sg False T) ∨
  ∃ es out, Prefix u (chunkBits es) ∧ Endpoint X N es out ∧
    Model X (chunkBits es) (chunkSign (some false) es) (X.guard out = true ∧ X.sorted es) (budget X N es)

/-- The elapsed clock of an unmasked checked timed row. -/
def checkedRun (T : ℕ) (bits : List Bool) (sg : Option Bool) : Prop :=
  ∃ t < T, ∃ q bank, StackRuns (replay (code P lib mark)) t (.site Processor.start,bits)
    (TrustedClock.installed Layout.input X.raw) (q,[]) bank ∧ Checked q sg

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryLiveTemplate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet Packing.BankPacket Packing.Word

variable {E I Orig : Type} {s C : ℕ}
variable {α β γ δ η : Type*}

/-- The static types of the cell's public operand fields. -/
structure Template (E I Orig : Type) (s C : ℕ) where
  /-- Box tags and fixed one-copy crossing metadata, in per-site order. -/
  boxes : Fin s → List (Source.Box Orig)
  /-- Each typed per-site record has a fixed number of scalar arithmetic operands. -/
  format : Fin s → List (RecordCode I)
  /-- Source operand containing this cell's number of private assignment bits. -/
  privateWires : Fin C → E
  /-- Fixed list shapes of the reported gadget subtotals and their address operands. -/
  reports : Fin C → List (List E)

/-- Output word of the shared sparse site-record emitter. -/
abbrev Template.RowPin (T : Template E I Orig s C) := Σ i : Fin s, Fin (tape (T.format i)).length

/-- Numeric fields in the public word table after adjoining the shared row outputs. -/
abbrev Template.Fields (T : Template E I Orig s C) := E ⊕ T.RowPin

/-- The typed sparse directory on the branch determined by the input operand values. -/
def Template.directory (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) : SiteWords.Directory (Fin s) Orig C where
  sites := List.finRange s
  owner := owner
  boxes := T.boxes
  rows i := (T.format i).map (RecordCode.read (fields i))
  privateWires c := args (T.privateWires c)
  reports c := (T.reports c).map (List.map args)

/-- Interpretation of both kinds of upstream word pin. -/
def Template.arguments (T : Template E I Orig s C) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.Fields → ℕ :=
  Sum.elim args fun z => ((tape (T.format z.1))[z.2.val]).eval (fields z.1)

def reportAtoms (T : Template E I Orig s C) (c : Fin C) : List (Atom T.Fields C) :=
  .literal (T.reports c).length :: (T.reports c).flatMap (fun v =>
    .literal v.length :: v.map (fun e => .field (.inl e)))

def rowAtoms (T : Template E I Orig s C) (i : Fin s) : List (Atom T.Fields C) :=
  ((List.finRange (tape (T.format i)).length).drop 1).map (fun j => .field (.inr ⟨i,j⟩))

def group (xs : List α) (owner : α → β) (values : α → List γ) : List (β × γ) :=
  xs.flatMap fun i => (values i).map (Prod.mk (owner i))

/-- Fixed array of geometry pins before adding the cell markers. Input-dependent
labels and operands change values but never change the array length or order. -/
def Template.atoms (T : Template E I Orig s C) : List (Owner s C × Atom T.Fields C) :=
  group (List.finRange C) Sum.inr (fun c => [.field (.inl (T.privateWires c)),.boxes c]) ++
  group (List.finRange s) Sum.inl (fun i => (SiteWords.boxWords (T.boxes i)).map Atom.literal) ++
  group (List.finRange C) Sum.inr (fun c => [.rows c]) ++
  group (List.finRange s) Sum.inl (rowAtoms T) ++ group (List.finRange C) Sum.inr (reportAtoms T)

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryReferences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Part Box boxPart plan)
open BorderVNP.CellPacketGeometry

variable {C : ℕ} {S Orig E : Type}

/-- First and last raw public ordinal of a typed span. -/
def Span.reference {raw : List (Fin C × ℕ)} {c : Fin C} {pos size : ℕ}
    (sp : Span raw c pos size) : Reference raw.length E :=
  .words sp.first.ordinal sp.last.ordinal

/-- Row-major reference for the box at one actual site and box index. -/
def Directory.boxReference (D : Directory S Orig C) (pin : Orig → E)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) : Reference D.words.length E :=
  match h : (D.boxes D.sites[i.val])[j.val] with
  | .inl fs => (D.boxSpan i j fs h).reference
  | .inr a => .site (pin a)

/-- Descriptor source rows for one site's boxes, before any cell selection. -/
def Directory.siteReferences (D : Directory S Orig C) (pin : Orig → E) (i : Fin D.sites.length) :=
  List.ofFn (D.boxReference pin i)

/-- The complete second-sort source directory, including the reserved descriptor
triples following the static final chunk of each cell. -/
def Directory.referenceRows (D : Directory S Orig C) (pin : Orig → E) :
    List (Fin C × Reference D.words.length E) :=
  (List.ofFn fun c : Fin C => (c,(D.headerSpan c).reference)) ++
    (List.ofFn fun i : Fin D.sites.length =>
      (D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).flatten ++
    (List.ofFn fun c : Fin C => [(c,(D.tailSpan c).reference),(c,.blank),(c,.blank),(c,.blank)]).flatten

def keep {α : Type*} (c : Fin C) (xs : List (Fin C × α)) : List α :=
  (xs.filter fun x => decide (x.1 = c)).map Prod.snd

theorem keep_tag {α : Type*} (c a : Fin C) (xs : List α) :
    keep c (xs.map (Prod.mk a)) = if a = c then xs else [] := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    by_cases h : a=c <;> simp [keep,h] at ih ⊢
    exact ih

theorem keep_append {α : Type*} (c : Fin C) (xs ys : List (Fin C × α)) :
    keep c (xs++ys) = keep c xs ++ keep c ys := by simp [keep]

theorem keep_groups {α β : Type*} (c : Fin C) (xs : List β) (f : β → List (Fin C × α)) :
    keep c (xs.flatMap f) = xs.flatMap (fun i => keep c (f i)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,keep_append,ih]

theorem flat_ofFn {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (List.ofFn f).flatten = (List.finRange n).flatMap f := by
  simp only [List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]

theorem singleton_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn (fun i => [f i])).flatten = List.ofFn f := by
  rw [flat_ofFn,← List.map_eq_flatMap]
  simp only [List.finRange,List.map_ofFn,Function.comp_def]

theorem by_cell {α : Type*} (c : Fin C) (f : Fin C → List α) :
    keep c ((List.ofFn fun a : Fin C => (f a).map (Prod.mk a)).flatten) = f c := by
  rw [flat_ofFn,keep_groups]
  simp only [keep_tag]
  have h : ∀ xs : List (Fin C), xs.flatMap (fun a => if a=c then f a else []) =
      (owned c id xs).flatMap f := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases eq : a=c <;> simp [owned,eq] at ih ⊢ <;> exact ih
  rw [h]
  rw [OAI.Computability.BorderVNP.CellPacketGeometry.SiteWords.filter_one _ _ (List.nodup_finRange C)]
  simp

/-- Native-order references of one cell, before its three local scan reservations. -/
def Directory.cellReferences (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    List (Reference D.words.length E) :=
  (D.headerSpan c).reference ::
    (List.ofFn fun i : Fin D.sites.length =>
      if D.owner D.sites[i.val] = c then D.siteReferences pin i else []).flatten ++
    [(D.tailSpan c).reference]

/-- Stable filtering by the evaluated owner leaves the native schedule followed
by exactly three all-zero descriptors. -/
theorem Directory.filter_referenceRows (D : Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((D.referenceRows pin).filter (fun x => decide (x.1=c))).map Prod.snd =
      D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  change keep c _ = _
  simp only [Directory.referenceRows,keep_append]
  have head := by_cell c (fun a => [(D.headerSpan a).reference (E := E)])
  have tail := by_cell c (fun a => [(D.tailSpan a).reference (E := E),.blank,.blank,.blank])
  simp only [List.map_cons,List.map_nil,singleton_ofFn] at head
  simp only [List.map_cons,List.map_nil] at tail
  rw [head,tail]
  simp only [flat_ofFn,keep_groups,keep_tag,
    Directory.cellReferences,List.cons_append,List.nil_append,List.append_assoc]

end CellPacketGeometry.SiteWords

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

/-- Descriptor origin tags: all cell headers, one per original or paid site box,
then the four tail reservations per cell. These are pinned before the site
owners are evaluated. -/
def Template.chunkLabels (T : Template E I Orig s C) : List (Owner s C) :=
  (List.finRange C).map Sum.inr ++
    (List.finRange s).flatMap (fun i => List.replicate (T.boxes i).length (.inl i)) ++
    (List.finRange C).flatMap (fun c => List.replicate 4 (.inr c))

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

/-- Length of a source block in raw order ignores all current cell labels. -/
theorem siteRows_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    (siteRows owner emit sites).length = (sites.map fun s => (emit s).length).sum := by
  simp [siteRows,List.length_flatMap,tag]

theorem constant_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) (n : ℕ)
    (shape : ∀ s, (emit s).length = n) : (siteRows owner emit sites).length = sites.length*n := by
  rw [siteRows_length]
  simp only [shape]
  rw [show (fun _ : S => n) = Function.const S n from rfl,List.map_const,List.sum_replicate_nat]

theorem headers_length (D : Directory S Orig C) : D.headers.length = C*2 := by
  unfold Directory.headers cellRows
  rw [constant_length _ _ _ 2 (fun _ => rfl),List.length_finRange]

theorem counts_length (D : Directory S Orig C) : D.counts.length = C := by
  unfold Directory.counts cellRows
  rw [constant_length _ _ _ 1 (fun _ => rfl),List.length_finRange,Nat.mul_one]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryReserved
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (boxPart plan chunks)
open RoutingISA.CellPacket

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {slot : Orig → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

theorem selected_eq (D : SiteWords.Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((List.finRange (D.referenceRows pin).length).filter
      (fun i => decide (((D.referenceRows pin).get i).1 = c))).map (fun i => ((D.referenceRows pin).get i).2) =
    D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  have eqn := congrArg (fun ys : List (Fin C × Reference D.words.length E) =>
    (ys.filter (fun r => decide (r.1=c))).map Prod.snd) (List.map_get_finRange (D.referenceRows pin))
  refine Eq.trans ?_ (D.filter_referenceRows pin c)
  simpa only [List.filter_map,List.map_map,Function.comp_def] using eqn

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSiteOperands
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G_C235 := (output e p bin perm positive first q).layout
variable (a : S)

/-- The fine site of one inserted template node in the sewn layout. -/
def seedSite (v : TemplateSite e) : (G_C235 e p bin perm positive first q).Site := .inr ⟨a,v⟩

noncomputable abbrev J_C235 := blocks p.layout bin perm m a
variable {C : Type} (cell : (G_C235 e p bin perm positive first q).Site → C)
variable (aux : (G_C235 e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G_C235 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C235 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)

/-- The actual raw operand vector at this seed, using its assigned merged box IDs. -/
noncomputable def physicalRaw : Raw e → ℕ
  | .inl i => i.elim (J_C235 p bin perm (m := m) a) (q a).val
  | .inr ⟨v,none⟩ =>
    let G := G_C235 e p bin perm positive first q
    let u : G.Site := .inr ⟨a,v⟩
    CellAddresses.siteBase G cell (cell u) siteID aux ⟨u,rfl⟩
  | .inr ⟨v,some none⟩ => boxID v
  | .inr ⟨v,some (some b)⟩ => (reference e v b).elim 0 fun z =>
    let G := G_C235 e p bin perm positive first q
    cableBase G cell aux edgeID portID (.inr (.inr ⟨a,z.1⟩)) z.2

variable (W : CellBanks (G_C235 e p bin perm positive first q) cell aux)

end Packing.BankSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSitePhysicalHooks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankSite

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell CellSparse BankCircuit BankJoint
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C236 := (output e p bin perm positive first q).layout
variable (a : S)
noncomputable abbrev J_C236 := blocks p.layout bin perm m a
variable {C : Type} (cell : (G_C236 e p bin perm positive first q).Site → C)
variable (aux : (G_C236 e p bin perm positive first q).Site → ℕ)
variable {ns ne np : ℕ} (siteID : (G_C236 e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G_C236 e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (boxID : TemplateSite e → ℕ)
variable (W : CellBanks (G_C236 e p bin perm positive first q) cell aux)

variable (binName : S → ℕ) (siteName : p.layout.Site → ℕ)
abbrev Old (d : Fin D) := {z : p.layout.Edge // bin z = some (perm d a)}

noncomputable abbrev loc := (terminalLayout (J_C236 p bin perm (m := m) a) m (q a).val).port (.inr (.inl ()))

/-- The actual incident equality row of the physical hook at its terminal end. -/
noncomputable def terminalHook (d : Fin D) (z : Old p bin perm a d) (src : Bool) : Record :=
  let G := G_C236 e p bin perm positive first q
  let u := seedHook e p bin perm a d z src
  let v := incidentSite G u false
  let row := descriptor p.layout bin perm m binName z (some (d,true))
  stagedHookRecord G cell (cell v) edgeID portID siteID aux ⟨v,rfl⟩ (incidentWire G u false) row false
    (loc e p bin perm q a).base

end Packing.BankSite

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

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G := (output e p bin perm positive first q).layout

/-- Only the retained and hook wires are joined to the prior or gathered bank.
On a cut self-loop the old table reads its source hook. The fixed profile-internal
cables already have ties in their frozen packets. -/
def gathered : (G e p bin perm positive first q).Site → (G e p bin perm positive first q).Edge → Prop
  | .inl old, .inl (.inr c) => p.layout.src c.val.1 ≠ old
  | _, .inl _ | _, .inr (.inl _) => True
  | _, .inr (.inr _) => False

/-- Every retained site inherits its previous static metadata once. Every
new site contributes its fixed table and packet. The tie allowance covers
one public equality guard and its serialized fields. -/
noncomputable def nextPrior (prior : p.layout.Site → ℕ) (v : (G e p bin perm positive first q).Site) :=
  Sum.elim prior (fun z : Σ _ : A, TemplateSite e => staticLoad e first z.2) v +
    1100 * tieRows (G e p bin perm positive first q) (gathered e p bin perm positive first q v) v

/-- Actual cumulative payload allowance. The prior site's area is carried
once. Its old cable and port words are staged once, and a new site's rectangular
bank and its expanded paid visits are charged at the selected multiplicity. -/
noncomputable def nextPayload (payload : p.layout.Site → ℕ) : (G e p bin perm positive first q).Site → ℕ
  | .inl old => payload old + (incidentWidth p.layout old + portWidth p.layout old)
  | .inr ⟨a,v⟩ => volume e (blocks p.layout bin perm m a) (q a).val v

end Packing.InheritedBank

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] (place : N.Site → G)
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (invStep : ∀ j, ∃ k, step k = (step j)⁻¹) (k h : ℕ)

/-- A public integer congestion bound shared by all allowed directed neighbor cables. -/
def cableWidth (G : Type) [Fintype G] (k h : ℕ) : ℕ :=
  8*k*(h+1) + Nat.clog 2 (Fintype.card G)

/-- The actual ordered walks, with one common public upper bound on all visit totals. -/
structure Routed where
  /-- Sequence of adjacent host sites for every fine wire. -/
  walk : ∀ e : N.Edge, (CayleyPaths.graph step invStep).Walk (place (N.src e)) (place (N.dst e))
  /-- All inserted boxes at a tile, counting each visit separately. -/
  visits : ∀ g, (∑ e, (walk e).support.count g) ≤ cableWidth G k h

variable {N place step invStep k h} (r : Routed N place step invStep k h)

/-- The physical subdivision used for the exact equality factors in this placement. -/
abbrev wireRoutes := WalkLayout.routes N _ place r.walk position

/-- The private site-to-cell map on all original and inserted equality boxes. -/
abbrev cell := WalkLayout.cells N _ place r.walk position

/-- For a bit network the sum of all crossing widths leaving each cell is bounded by
its total visit count. -/
theorem outgoing_le (unit : ∀ e, N.width e ≤ 1) (g : G) :
    (N.subdivide (wireRoutes position r)).crossingLoad (cell position r) g ≤ cableWidth G k h := by
  apply (WalkLayout.crossingLoad_le N _ place r.walk position g).trans
  apply le_trans _ (r.visits g)
  exact sum_le_sum fun e _ => (Nat.mul_le_mul_right _ (unit e)).trans_eq (one_mul _)

variable [Fintype J]
include r

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalInitialGridRouted
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Diagonal.CellEntries Shortening
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {G J : Type} [Group G] [Fintype G] [Fintype J]
    {place : N.Site → G} {step : J → G} {invStep : ∀ j, ∃ k, step k = (step j)⁻¹} {k h : ℕ}
    (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (r : Routed N place step invStep k h) (unit : ∀ e, N.width e ≤ 1)

/-- Channel numbering and the congestion certificate used by the placed grid. -/
noncomputable def routedPacking :
    ((N.subdivide (wireRoutes position r)).cellNetwork (cell position r) position).ChannelPacking
      (fun q : G × J => q.1) (fun q => q.1 * step q.2) (cableWidth G k h) :=
  (N.subdivide (wireRoutes position r)).cayleyPacking (cell position r) position step _
    (fun e => (WalkLayout.adjacent N (CayleyPaths.graph step invStep) place r.walk position e).2)
    (outgoing_le position r unit)

variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (sites : PowerSites Team Param Gadget b N tags)

variable [CommSemiring E] (values : Gadget → E)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridPublic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable {n : ℕ} (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public endpoint-multiplicity budget depending only on the number of slots, the
host size and a common upper bound on the number of fine vertices. -/
def endpointBudget (n s V : ℕ) := 3 * (blockWidth n V + blockWidth s V)

/-- The public grid and external port directory are reconstructed without a fine
network, a choice of private routes, or any of its table entries. -/
def publicGrid (bits : P → ℕ) (s h : ℕ) : Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget n s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) n (input p)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedPostlude
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TrustedClock

variable {Q Γ : Type} {p r k a m g : ℕ}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)



/-- Every processor phase reachable after the RAM exits to its outgoing frame. -/
def postlude : Processor.Label P Q (m+1) g → Prop
  | .block (.loop _ (.close ..)) | .block (.finish ..) | .block (.done _) | .block .invalid |
    .close .. | .sort .. | .reject => True
  | _ => False

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedRowStart
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape RAMTape.PublicExprMachine BurstRAM TeamLocalClock TeamPrivateFragment TeamTapeHandoff
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}
variable (X : Site P lib mark n d e w)

local notation "initial" => TrustedClock.installed (Layout.input (r:=r) (k:=k) (d:=(m+1)*g)) X.raw

local notation "decoded" => Startup.decoded X.pub X.frame X.block (Startup.remaining p X.frame X.limit) X.cap []

/-- The physically installed ordinary site after the incoming frame is decoded. -/
noncomputable def decodedSite :=
  installStacks Processor.endpoint X.base (installStacks Endpoint.startup (X.base ∘ Processor.endpoint) decoded)

/-- The installed trusted timer and the physically decoded incoming frame. -/
noncomputable def startBank := installStacks TeamClocked.Port.user initial (decodedSite X)

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Scan exactly the half-open interval of descriptors for the selected cell. -/
def chunksLoop : Code := .whileLt 2 3 oneChunk

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFinishPack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Fill the four compact-writer input registers from the enclosing packet controls. -/
def packSetup : Code := .block [.copy 2 8, .copy 3 6, .binary .sub 4 20 6, .copy 5 7]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFinish
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Final native instructions for a packed private call. -/
def finish : Code := .seq writeSuffix (.seq (.seq packSetup CompactWrite.writer) countBurst)

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInitializer
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM RationalHitting.StackLanguage CellPacketEncode Packing.Directory.ISA

/-- Public code for a complete private-cell argument, independent of all directory data. -/
def initializer : Code := .seq chunksLoop finish

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamSiteTimedDictionary
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM UniversalMachine Filter TeamTapeHandoff
open TeamContraction TeamContraction.ProcessorSlots TeamSiteConsistency TeamSiteTraversal
open scoped Classical

variable {pc reg k routines m g : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
local notation "body" => code P lib mark
local notation "input" => Layout.input (r:=reg) (k:=k) (d:=(m+1)*g)

/-- The actual signed leaf set after the independent trusted startup has been
charged against the fixed source site clock. -/
noncomputable def installedLeaves (n : ℕ) (raw : List Bool) :=
  TeamContraction.Replay.leaves body (negative P) (n^36-TeamClocked.prepSteps 25 n)
    (.site Processor.start) (TrustedClock.installed input raw)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSelected
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
  {boot eval : Code} {bank mem pre post after hs b mb}

def enterBody (f : BroadcastFrame) (startup : Runs pub mac boot bank mem pre post after)
    (header : Runs pub mac readBroadcast post after hs b mb) (stable : f.Stable (readings b))
    (positive : (mb f.dst).val ≠ 0) (x : Returns eval pub mac (Function.update b 10 (mb f.dst)) mb) :
    Returns (dispatchTable boot eval) pub mac bank mem := by
  have branch : Runs pub mac (select eval) b mb (dispatchEvents f mb x.val.1) x.val.2.1 x.val.2.2 :=
    (select_iff f eval b mb stable).mpr ⟨_,rfl,by simpa only [positive,ite_false] using x.property⟩
  exact ⟨(pre++(hs++dispatchEvents f mb x.val.1),x.val.2),startup.seq (header.seq branch)⟩

variable {R r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool}
  {u : Fin (R+1)} {ibase hbase starbase header dst : ℕ}

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPieces
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P A : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
noncomputable abbrev G_C246 := (output e p bin perm positive first q).layout

/-- The clipped descriptor actually emitted for a charged or uncharged old cable. -/
noncomputable def priorDescriptor (z : p.layout.Edge) (b : Band D) : CutDescriptor :=
  match h : bin z with
  | none => frozenDescriptor p.layout 0 z b
  | some c => descriptor p.layout bin perm m binName (⟨z,h⟩ : {u // bin u = some c}) b

variable (v : p.layout.Site) (z : Incident p.layout v) (b : Band D)

omit [Fintype P] [Fintype S] [Field K] in
/-- The emitted interval width is exactly the live physical band width. -/
theorem priorSpan : (layout p.layout bin perm m).width (z.val,b) = (priorDescriptor (m := m) p bin perm binName z.val b).span := by
  unfold priorDescriptor
  split
  · rename_i h
    exact frozen_width p.layout bin perm m 0 z.val h b
  · rename_i c h
    exact descriptor_width p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b

omit [Fintype P] [Fintype S] [Field K] in
/-- Clipping preserves the public within-cable order, including empty frozen bands. -/
theorem priorOrdinal (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    ((p.layout.bandOrder (label p.layout bin perm m) z.val b k).val).val =
      (priorDescriptor (m := m) p bin perm binName z.val b).localStart+k.val := by
  unfold priorDescriptor
  split
  · rename_i h
    cases b with
    | none => simpa [frozenDescriptor,CutDescriptor.localStart,cutOffset] using frozen_oldBit p.layout bin perm m z.val h k
    | some u =>
      have hk := k.isLt.trans_eq (frozen_width p.layout bin perm m 0 z.val h (some u))
      simp [frozenDescriptor,CutDescriptor.span,overlapWidth,cutOffset] at hk
  · rename_i c h
    exact bandOrder_eq_oldBit p.layout bin perm m binName (⟨z.val,h⟩ : {u // bin u = some c}) b k

omit [Fintype P] [Fintype S] [Field K] in
/-- The end of a clipped descriptor fits even if its band is empty. -/
theorem priorEnd :
    let row := priorDescriptor (m := m) p bin perm binName z.val b
    row.localStart+row.span ≤ p.layout.width z.val := by
  intro row
  have hw : row.width = p.layout.width z.val := by dsimp only [row,priorDescriptor]; split <;> rfl
  rw [← hw]
  simp only [CutDescriptor.localStart,CutDescriptor.span,overlapWidth,cutOffset]
  omega

variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old)
variable (nextID : (G_C246 e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)

/-- All compact equality rows of the site: one per incident cable band and one per attached port. -/
abbrev LayerRow := (Incident p.layout v × Band D) ⊕ Attached p.layout v

/-- Exterior attachments are inherited by the same old fine site. -/
def portOfOld (u : Attached p.layout v) : Attached (G_C246 e p bin perm positive first q) (.inl v) :=
  ⟨u.val,congrArg Sum.inl u.property⟩

/-- Public interval between the exact old and successor incidence arrays. -/
noncomputable def layerSlice : LayerRow p v → Slice
  | .inl (z,b) =>
    let d := priorDescriptor (m := m) p bin perm binName z.val b
    ⟨wireStart p.layout oldID portID v z + d.localStart,
      wireStart (G_C246 e p bin perm positive first q) nextID portID (.inl v)
        (oldBandWire e p bin perm positive first q v z b),d.span⟩
  | .inr u =>
    ⟨portStart p.layout oldID portID v u,portStart (G_C246 e p bin perm positive first q) nextID portID
      (.inl v) (portOfOld e p bin perm positive first q v u),bits u.val⟩

/-- The lane in the new physical array which the old tensor table reads. -/
noncomputable def laneOfOld : InputLane p.layout v → InputLane (G_C246 e p bin perm positive first q) (.inl v)
  | .inl ⟨z,k⟩ =>
    let u := (p.layout.bandIndex (label p.layout bin perm m) z.val).symm k
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,Fin.cast
      (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  | .inr ⟨u,k⟩ => .inr ⟨portOfOld e p bin perm positive first q v u,k⟩

omit [Fintype P] in
/-- The physical source selected at a specific compressed band is exactly that successor cable and lane. -/
theorem lane_band (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    laneOfOld e p bin perm positive first q v (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩) =
      .inl ⟨oldBandWire e p bin perm positive first q v z b,
        Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k⟩ := by
  let E := p.layout.bandIndex (label p.layout bin perm m) z.val
  let g (u : Σ b : Band D, Fin ((layout p.layout bin perm m).width (z.val,b))) :
      InputLane (G_C246 e p bin perm positive first q) (.inl v) :=
    .inl ⟨oldBandWire e p bin perm positive first q v z u.1,
      Fin.cast (oldBandWire_width e p bin perm positive first q v z u.1).symm u.2⟩
  exact congrArg g (E.symm_apply_apply ⟨b,k⟩)

/-- The physical reconstruction map between flattened incidence words. -/
noncomputable def layerRead : Fin (incoming p.layout v) → Fin (incoming (G_C246 e p bin perm positive first q) (.inl v)) :=
  (sourceOrder (G_C246 e p bin perm positive first q) nextID portID (.inl v)) ∘
    (laneOfOld e p bin perm positive first q v) ∘ (sourceOrder p.layout oldID portID v).symm

/-- The whole compressed interval table of a retained site. -/
noncomputable def layerCuts : List Slice :=
  List.ofFn fun i : Fin (Fintype.card (LayerRow p v)) =>
    layerSlice e p bin perm binName positive first q v oldID nextID portID ((Fintype.equivFin _).symm i)

/-- Every actual old-site row occurs in this table, and all table rows come from such a physical interval. -/
theorem mem_layerCuts {x : Slice} :
    x ∈ layerCuts e p bin perm binName positive first q v oldID nextID portID ↔
      ∃ r, x = layerSlice e p bin perm binName positive first q v oldID nextID portID r := by
  simp only [layerCuts,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨Fintype.equivFin _ r,by simp⟩

end Packing.Inherited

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

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {ne np : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- The physical incoming array has one lane for every distinct incident cable
bit and attached external bit; the virtual site's self-loops appear once. -/
theorem incoming_eq_widths :
    incoming N v = incidentWidth N v + portWidth N v := by
  let wire := (Fintype.equivFin N.Edge).toEmbedding
  let port := (Fintype.equivFin P).toEmbedding
  have h := Fintype.card_congr (sourceOrder N wire port v)
  rw [Fintype.card_fin] at h
  simpa only [InputLane,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,incidentWidth,portWidth]
    using h.symm

variable {m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m) (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G_C247 := (output e p bin perm positive first q).layout

variable (old : p.layout.Site) {next : ℕ} (oldID : p.layout.Edge ↪ Fin ne)
  (newID : (G_C247 e p bin perm positive first q).Edge ↪ Fin next)

end Packing.Inherited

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

/-- Two equal-size regions, cable-major and copy-major, of the intrinsic paid-site work bank. -/
def work := c*(∑ r,w r) + c*(∑ r,w r)

/-- Addresses of the actual cable bundles in the current incoming array. -/
def source (r : Fin n) := work w c + starts r

/-- A fresh persistent site with one local box, one layer, and the certified work extent. -/
def born (f : Factor) : Site :=
  ⟨work w c,incoming,[[f]],[(PaidBinding.fragment w c 0 0 (source w c starts) [[f]]).records]⟩

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)
    (starts : Fin (Fintype.card (Bundle (e.net a) v)) → ℕ)







end Packing.Inherited.PaidSite

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (v : N.Site)

/-- Pack the actual old incident words and attached exterior ports in virtual-cell order. -/
noncomputable def inputWords (z : ∀ c : Incident N v, Fin (N.width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) : Bool :=
  ((sourceOrder N edgeID portID v).symm k).elim (fun b => z b.1 b.2) (fun b => x b.1 b.2)

variable [NeZero D] {K : Type*} [Field K] {m : ℕ} (e : PaidIdentity K D m)
    (p : Pack D P bits K) {A : Type} [Fintype A] (bin : p.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
    (q : Counts e p bin perm)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals
open scoped Classical

variable {D m ne nf np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G_C250 := (output e p bin perm positive first q).layout

variable (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin ne)
    (nextID : (G_C250 e p bin perm positive first q).Edge ↪ Fin nf) (portID : P ↪ Fin np)

/-- Transfer a physical cover to a site state with the same certified input extent. -/
theorem Covers.castOld {a b n : ℕ} {cuts : List Slice} {read : Fin b → Fin n} (ha : a = b)
    (cover : Covers b n cuts read) : Covers a n cuts (read ∘ Fin.cast ha) := by
  subst a
  exact cover

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedCovers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (v : p.layout.Site)
noncomputable abbrev G_C251 := (output e p bin perm positive first q).layout
variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old) (nextID : (G_C251 e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)
local notation3 (prettyPrint := false) "G₀" => G_C251 e p bin perm positive first q
local notation3 (prettyPrint := false) "rows₀" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 (prettyPrint := false) "cuts₀" => layerCuts e p bin perm binName positive first q v oldID nextID portID
local notation3 (prettyPrint := false) "read₀" => layerRead e p bin perm positive first q v oldID nextID portID
local notation3 (prettyPrint := false) "old₀" => sourceOrder p.layout oldID portID v
local notation3 (prettyPrint := false) "new₀" => sourceOrder G₀ nextID portID (.inl v)
local notation3 (prettyPrint := false) "d₀" => priorDescriptor (m := m) p bin perm binName

theorem row_limits (r : LayerRow p v) :
    (rows₀ r).oldStart + (rows₀ r).width ≤ incoming p.layout v ∧
      (rows₀ r).newStart + (rows₀ r).width ≤ incoming G₀ (.inl v) := by
  rcases r with ⟨z,b⟩ | u
  · let z' := oldBandWire e p bin perm positive first q v z b
    have h := priorEnd (m := m) p bin perm binName v z b
    have ho := wireEnd_le p.layout oldID portID v z
    have hn := wireEnd_le G₀ nextID portID (.inl v) z'
    have hw : (G₀).width z'.val = (d₀ z.val b).span :=
      (oldBandWire_width e p bin perm positive first q v z b).trans (priorSpan (m := m) p bin perm binName v z b)
    change wireStart p.layout oldID portID v z + (d₀ z.val b).localStart + (d₀ z.val b).span ≤ _ ∧
      wireStart G₀ nextID portID (.inl v) z' + (d₀ z.val b).span ≤ _
    refine ⟨?_, hw ▸ hn⟩
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left h _).trans ho)
  · exact ⟨portEnd_le p.layout oldID portID v u,portEnd_le G₀ nextID portID (.inl v)
      (portOfOld e p bin perm positive first q v u)⟩

theorem band_ordinal (z : Incident p.layout v) (b : Band D)
    (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    let kOld := old₀ (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩)
    kOld.val = (rows₀ (.inl (z,b))).oldStart+k.val ∧
      (read₀ kOld).val = (rows₀ (.inl (z,b))).newStart+k.val := by
  intro kOld
  constructor
  · rw [show kOld.val = _ from wireOrdinal p.layout oldID portID v z _,priorOrdinal (m := m) p bin perm binName]
    exact (Nat.add_assoc _ _ _).symm
  · change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ _)))).val = _
    rw [Equiv.symm_apply_apply,lane_band]
    exact wireOrdinal G₀ nextID portID (.inl v) (oldBandWire e p bin perm positive first q v z b)
      (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k)

theorem row_lane (r : LayerRow p v) (i : Fin ((rows₀ r).width)) :
    ∃ k : Fin (incoming p.layout v), k.val = (rows₀ r).oldStart+i.val ∧
      (read₀ k).val = (rows₀ r).newStart+i.val := by
  rcases r with ⟨z,b⟩ | u
  · let j := Fin.cast (priorSpan (m := m) p bin perm binName v z b).symm i
    exact ⟨_,band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j⟩
  · let k := old₀ (.inr ⟨u,i⟩)
    refine ⟨k,portOrdinal p.layout oldID portID v u i,?_⟩
    change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ (.inr ⟨u,i⟩))))).val = _
    rw [Equiv.symm_apply_apply]
    exact portOrdinal G₀ nextID portID (.inl v) (portOfOld e p bin perm positive first q v u) i

/-- The genuine sparse intervals of this retained site cover exactly its named old
incidence lanes in the two virtual address arrays, for every histogram branch. -/
theorem layer_covers : Covers (incoming p.layout v) (incoming G₀ (.inl v)) cuts₀ read₀ := by
  have hm {x : Slice} : x ∈ cuts₀ ↔ ∃ r, x = rows₀ r :=
    mem_layerCuts e p bin perm binName positive first q v oldID nextID portID
  have lim := row_limits e p bin perm binName positive first q v oldID nextID portID
  have hold : ∀ s ∈ cuts₀, s.oldStart+s.width ≤ incoming p.layout v := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).1
  have hnew : ∀ s ∈ cuts₀, s.newStart+s.width ≤ incoming G₀ (.inl v) := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).2
  refine ⟨hold,hnew,?_,?_⟩
  · intro s hs i
    obtain ⟨r,rfl⟩ := (hm.mp hs)
    obtain ⟨k,hk,hn⟩ := row_lane e p bin perm binName positive first q v oldID nextID portID r i
    exact (congrArg (fun x => (read₀ x).val) (Fin.ext hk).symm).trans hn
  · intro k
    obtain ⟨(⟨z,i⟩ | ⟨u,i⟩),rfl⟩ := (old₀).surjective k
    · obtain ⟨⟨b,j⟩,rfl⟩ := (p.layout.bandIndex (label p.layout bin perm m) z.val).surjective i
      let r : LayerRow p v := .inl (z,b)
      refine ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,Fin.cast (priorSpan (m := m) p bin perm binName v z b) j,?_⟩
      exact (band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j).1.symm
    · let r : LayerRow p v := .inr u
      exact ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,i,(portOrdinal p.layout oldID portID v u i).symm⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedDenseOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellAddresses

open scoped Classical

variable {D M np : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (rows : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : N.Site)

noncomputable abbrev dense := Names.denseLayout N rows

theorem source (e : N.Edge) : (dense N rows).src (Names.denseSlot N rows e) = N.src e :=
  Names.src_slot N _ _ e

theorem dest (e : N.Edge) : (dense N rows).dst (Names.denseSlot N rows e) = N.dst e :=
  Names.dst_slot N _ _ e

/-- A compacted live edge carries every original lane. -/
theorem dense_width (e : N.Edge) : (Names.denseLayout N rows).width (Names.denseSlot N rows e) = N.width e :=
  Names.width_slot N _ _ e

noncomputable def inside : N.InsideEdge id v ≃ (dense N rows).InsideEdge id v :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e = v ∧ N.dst e = v) ↔ ((dense N rows).src (Names.denseSlot N rows e) = v ∧ (dense N rows).dst (Names.denseSlot N rows e) = v)
    rw [source,dest])

noncomputable def crossing : N.CrossingEdge id ≃ (dense N rows).CrossingEdge id :=
  (Names.denseSlot N rows).subtypeEquiv (fun e => by
    change (N.src e ≠ N.dst e) ↔ (dense N rows).src (Names.denseSlot N rows e) ≠ (dense N rows).dst (Names.denseSlot N rows e)
    rw [source,dest])

noncomputable def boundary_C251 : Boundary N id v ≃ Boundary (dense N rows) id v :=
  (crossing N rows).subtypeEquiv (fun e => by
    change (N.src e.val = v ∨ N.dst e.val = v) ↔ ((dense N rows).src (Names.denseSlot N rows e.val) = v ∨ (dense N rows).dst (Names.denseSlot N rows e.val) = v)
    rw [source,dest])

noncomputable def supplied_C251 : Supplied N id v ≃ Supplied (dense N rows) id v :=
  Equiv.sumCongr (boundary_C251 N rows v) (Equiv.refl _)

theorem supplied_width_C251 (u : Supplied N id v) :
    suppliedWidth (dense N rows) id v (supplied_C251 N rows v u) = suppliedWidth N id v u := by
  rcases u with e|p
  · exact dense_width N rows e.val.val
  · rfl

theorem guessed_size :
    guessedSize (dense N rows) id v = guessedSize N id v := by
  unfold guessedSize
  rw [← (inside N rows v).sum_comp]
  exact Finset.sum_congr rfl (fun e _ => dense_width N rows e.val)

variable [Fintype P]

/-- The compacted virtual site has exactly its old incoming bit count. -/
theorem dense_incoming : incoming (Names.denseLayout N rows) v = incoming N v := by
  unfold incoming
  rw [guessed_size N rows v]
  congr 1
  unfold suppliedSize
  rw [← (supplied_C251 N rows v).sum_comp]
  exact Finset.sum_congr rfl (fun u _ => supplied_width_C251 N rows v u)

theorem start_equiv_C251 {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (a : A ↪ ℕ) (b : B ↪ ℕ) (wa : A → ℕ) (wb : B → ℕ)
    (row : ∀ x, b (e x) = a x) (width : ∀ x, wb (e x) = wa x) (x : A) :
    CellSlabs.start b wb (e x) = CellSlabs.start a wa x := by
  unfold CellSlabs.start
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  rw [row x, row y, width y]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedRowNames
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

/-- Sparse slots reserved for the clipped endpoint rows and the attached port rows. -/
abbrev Row (old D np : ℕ) := ((Fin old × Band D) × Bool) ⊕ Fin np

variable {D m old np : ℕ} {K : Type*} {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Name one site's intervals in the public rectangle; loops select the source column. -/
noncomputable def name : LayerRow p v ↪ Row old D np where
  toFun
    | .inl (z,b) => .inl ((edgeID z.val,b),decide (p.layout.src z.val = v))
    | .inr u => .inr (portID u.val)
  inj' := by
    rintro (⟨z,b⟩|u) (⟨z',b'⟩|u') h
    · simp only [Sum.inl.injEq,Prod.mk.injEq] at h
      obtain ⟨⟨h₁,rfl⟩,_⟩ := h
      obtain rfl := Subtype.ext (edgeID.injective h₁)
      rfl
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (Subtype.ext (portID.injective (Sum.inr.inj h)))

/-- Integer indexing of the entire fixed rectangle, independent of all labels and widths. -/
noncomputable def order : Row old D np ≃ Fin (Fintype.card (Row old D np)) := Fintype.equivFin _

variable [Fintype P]

/-- Increasing order of this site's actual sparse source names. -/
noncomputable def index : Fin (Fintype.card (LayerRow p v)) ≃ LayerRow p v :=
  let r := (name p edgeID portID v).trans order.toEmbedding
  letI := LinearOrder.lift' r r.injective
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

/-- Comparing local indices is precisely comparing their public rectangle names. -/
theorem index_lt (i j : Fin (Fintype.card (LayerRow p v))) :
    order (name p edgeID portID v (index p edgeID portID v i)) <
      order (name p edgeID portID v (index p edgeID portID v j)) ↔ i < j := by
  let r := (name p edgeID portID v).trans order.toEmbedding
  let _ := LinearOrder.lift' r r.injective
  exact (Fintype.orderIsoFinOfCardEq (LayerRow p v) rfl).lt_iff_lt

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {S : Type} [Fintype S]
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S) (binName : S → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

local notation3 (prettyPrint := false) "sl" => layerSlice e p bin perm binName positive first q v edgeID nextID portID

/-- Actual emitted list of clipped rows for a retained site's history block. -/
noncomputable def orderedCuts : List Slice := List.ofFn (sl ∘ index p edgeID portID v)

/-- Sorting the rows of a site by public names preserves their exact multiplicities. -/
theorem ordered_perm : (orderedCuts p edgeID portID v e bin perm binName positive first q nextID).Perm
    (layerCuts e p bin perm binName positive first q v edgeID nextID portID) := by
  let a := Fintype.equivFin (LayerRow p v)
  let σ := (index p edgeID portID v).trans a
  have h := Equiv.Perm.ofFn_comp_perm σ (sl ∘ a.symm)
  simpa [orderedCuts,layerCuts,σ,a,Function.comp_def] using h

/-- Coverage of the old incidence words is independent of the order of the sparse ties. -/
theorem covers_perm {n m : ℕ} {read : Fin n → Fin m} {a b : List Slice}
    (p : a.Perm b) (h : Covers n m b read) : Covers n m a read where
  oldFit r hr := h.oldFit r (p.mem_iff.mp hr)
  newFit r hr := h.newFit r (p.mem_iff.mp hr)
  agrees r hr i := h.agrees r (p.mem_iff.mp hr) i
  covers k := by
    obtain ⟨r,hr,i,hi⟩ := h.covers k
    exact ⟨r,p.mem_iff.mpr hr,i,hi⟩

/-- Stable public execution realizes the same physical lane reconstruction as the geometric cut. -/
theorem ordered_covers : Covers (incoming p.layout v) (incoming (output e p bin perm positive first q).layout (.inl v))
    (orderedCuts p edgeID portID v e bin perm binName positive first q nextID)
    (layerRead e p bin perm positive first q v edgeID nextID portID) :=
  covers_perm (ordered_perm p edgeID portID v e bin perm binName positive first q nextID)
    (layer_covers e p bin perm binName positive first q v edgeID nextID portID)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedPlacementTies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)

/-- One final binding row per cable or attached argument at a virtual site. -/
abbrev Row (v : N.Site) := Incident N v ⊕ Attached N v

/-- Number of lanes tied by this single final binding row. -/
def width (v : N.Site) : Row N v → ℕ := Sum.elim (fun e => N.width e.val) (fun p => bits p.val)

/-- Persistent site's intrinsic start for the incident word. -/
noncomputable def localStart (v : N.Site) : Row N v → ℕ :=
  Sum.elim (wireStart N edgeID portID v) (portStart N edgeID portID v)

/-- Start of the same physical word in its owning cell's guessed or supplied regions. -/
noncomputable def physicalStart (v : {v : N.Site // cell v = c}) : Row N v.val → ℕ :=
  Sum.elim (wireBase N cell c edgeID portID (fun u => (state u).size) v)
    (portBase N cell c edgeID portID (fun u => (state u).size) v)

noncomputable abbrev offset (v : {v : N.Site // cell v = c}) :=
  siteBase N cell c siteID (fun u => (state u).size) v

/-- One contiguous equality tying a site's staged word to the real shared cable or port. -/
noncomputable def tie (v : {v : N.Site // cell v = c}) (r : Row N v.val) : Record :=
  .equal 1 (width N v.val r) ⟨offset N cell c siteID state v+(state v.val).work+localStart N edgeID portID v.val r,0,1⟩
    ⟨physicalStart N cell c edgeID portID state v r,0,1⟩

/-- Directory order uses the stable sparse IDs of the cables followed by the stable port IDs. -/
def rowID (v : N.Site) : Row N v ↪ Fin (M+np) :=
  ((((Function.Embedding.subtype _).trans edgeID).sumMap ((Function.Embedding.subtype _).trans portID))).trans finSumFinEquiv.toEmbedding

/-- Live rows at one site, in public ID order. -/
noncomputable def ordered (v : N.Site) : List (Row N v) :=
  let _ := LinearOrder.lift' (rowID N edgeID portID v) (rowID N edgeID portID v).injective
  Finset.univ.sort

/-- Final binding rows for the complete persistent input region. -/
noncomputable def ties (v : {v : N.Site // cell v = c}) : List Record :=
  (ordered N edgeID portID v.val).map (tie N cell c siteID edgeID portID state v)

variable (v : {v : N.Site // cell v = c}) (hs : (state v.val).incoming = incoming N v.val)
    (g : Fin (guessedSize N cell c) → Bool) (a : Fin (siteSize N cell c (fun u => (state u).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool)

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankInheritedScalarCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Shortening Epoch

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)

/-- A region containing a site counts at least its mandatory box descriptor. -/
theorem one_le_region (ex : Bool) (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) : 1 ≤ localRecords N ex prior payload test :=
  (one_le_siteRecords N ex prior payload v).trans
    (OAI.Computability.BorderVNP.Epoch.localRecords_mono N ex prior payload (fun _ h => h ▸ hv))

/-- Expanded regional records pay for the private payload and the distinct incoming words together. -/
theorem payload_incoming_le (prior payload : N.Site → ℕ) (v : N.Site)
    (test : N.Site → Prop) (hv : test v) :
    payload v + Inherited.incoming N v ≤ localRecords N true prior payload test := by
  let zero := fun _ : N.Site => 0
  have wires : Inherited.incoming N v ≤ localRecords N true zero zero (fun u => u = v) :=
    CellAddresses.wireCapacity_le N id v zero zero
  have boxes := exchange_site_records N true zero zero prior payload v
  change localRecords N true prior payload (fun u => u = v) + 1 =
    localRecords N true zero zero (fun u => u = v) + (prior v + (1 + payload v)) at boxes
  apply le_trans _ (OAI.Computability.BorderVNP.Epoch.localRecords_mono N true prior payload (s := fun u => u = v) (fun _ h => h ▸ hv))
  omega

end Packing.InheritedBank

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep InheritedBank

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type*} [Fintype P] {bits : P → ℕ}
    (e : PaidIdentity K D m) (p : Pack D P bits K) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

noncomputable abbrev G_C252 := (output e p bin perm positive first q).layout

/-- The scalar extent used by a retained tie fits in any tested region containing its old site. -/
theorem retained_extent_le (old : p.layout.Site) (s : Site) (prior payload : p.layout.Site → ℕ)
    (hin : s.incoming = incoming p.layout old) (hwork : s.work ≤ payload old)
    (test : (G_C252 e p bin perm positive first q).Site → Prop) (hmem : test (.inl old)) :
    max 1 (s.size + incoming (G_C252 e p bin perm positive first q) (.inl old)) ≤
      localRecords (G_C252 e p bin perm positive first q) true (nextPrior e p bin perm positive first q prior)
        (nextPayload e p bin perm positive first q payload) test := by
  let L := G_C252 e p bin perm positive first q
  let hist := nextPrior e p bin perm positive first q prior
  let pay := nextPayload e p bin perm positive first q payload
  apply max_le (one_le_region L true hist pay (.inl old) test hmem)
  apply le_trans _ (payload_incoming_le L hist pay (.inl old) test hmem)
  apply Nat.add_le_add_right
  rw [Site.size, hin, incoming_eq_widths p.layout old]
  exact Nat.add_le_add_right hwork _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSpecializedDense
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseReplay

open Crossing Shortening Adaptive Packing PackedHistoryCircuit.Normalized
open scoped BigOperators Classical

set_option maxHeartbeats 2000000

variable {D m k exp : ℕ} [NeZero D] {I P : Type} [Fintype I]
    {bits : P → ℕ} {Team Param Gadget K E : Type} [Fintype Team] [Fintype Param]
    [Field K] [Field E]

variable {steps : ℕ} {A : ℕ → Type*} {Bin : Fin steps → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : PackedHistoryCircuit.Normalized.Program (B := Bin) e view)

/-- Enumerate the ordered batch of original team positions at this stage. -/
local instance denseReplayPortFinite {n : ℕ} : Fintype (Port k Team n) := Replay.batchFinite k Team n

/-- Site, cable, external port and assignment bijections of the actual output save. -/
def Saved :=
  ∀ (i : Fin steps) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    Storage ((F.stage i c).result e q).pack.layout (view (i.val+1) (F.advance i c q)).pack.layout

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget)
    (save : Saved F)

end Diagonal.CellEntries.DenseReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V]
variable {active reserve o b w : ℕ}

/-- The shared geometry input table, selected once before any profile word is received. -/
noncomputable def geometryTable (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active)
    (fit : active ≤ reserve) (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :=
  GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryFixedReferences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

theorem row_length (T : Template E I Orig s C) (fields : Fin s → I → ℕ) (i : Fin s) :
    (((T.format i).map (RecordCode.read (fields i))).flatMap record).length = (tape (T.format i)).length-1 := by
  have h := congrArg List.length (tape_eval (fields i) (T.format i))
  simp only [fieldList,List.length_map,List.length_cons] at h
  omega

end LiveWords
end CellPacketGeometry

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

/-- Record fields of each individual source piece in source order, labeled
with the final site that owns it and its actual final cell. -/
def Directory.recordPieces (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    List (Fin s × (Fin C × ℕ)) :=
  D.sites.flatMap fun i => (tag (D.owner i) ((D.rows i).flatMap record)).map (Prod.mk (anchor i))

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridBatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)

/-- The same fine tensor in the ambient dimension of the host. Physical cell
coordinates are supplied by the routing construction. -/
abbrev inDimension (D' : ℕ) : Network D' P bits where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width := N.width
  attach := N.attach
  position _ := 0
  in_ball _ := by simp

end Crossing.Network

namespace Packing.DeckGrid

open BorderVNP.Cover BorderVNP.ParseBatch BorderVNP.ParseBatchVerifier
open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork MvPolynomial
open scoped Classical

/-- The degree-three network budget from Lemma 2.3. -/
def batchVolume (m r : ℕ) := 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3

/-- Actual public layout for the polynomial batch on the product of congruence covers.
The `r*m` leaf ordinals are consecutive within each query. -/
noncomputable def batchGrid {D : ℕ} (q depth m r : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Crossing.Network D (Fin r × Fin m) (fun _ => 1) :=
  GridPlacement.publicGrid position (step q (depth+2)) finProdFinEquiv order (fun _ => 1)
    (batchVolume m r) (q*(1+3*depth^3))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing
open scoped Classical
variable {D n : ℕ} {P G : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (N : Network D P bits) (input : P ≃ Fin n) (inject : Function.Injective N.attach)
variable (order : Fin (Fintype.card G) ≃ G) (slots : ℕ) (fit : n ≤ slots)

/-- Live leaves occupy the first `n` positions of the public slot space. The remaining
vertices retain their private internal numbering. -/
noncomputable def slotIndex : N.Site ↪ Fin slots ⊕ Fin (Fintype.card N.OtherSite) :=
  (N.siteOrder input inject).toEmbedding.trans
    ((Fin.castLEEmb fit).sumMap (Function.Embedding.refl _))

/-- Actual cell of each fine site using the paper's prescribed number of slots. -/
noncomputable def slotPlace (v : N.Site) : G :=
  order ((initialAddress (Fintype.card_pos (α := G)) slots (Fintype.card N.OtherSite)
    (N.slotIndex input inject slots fit v)).1)

end Crossing.Network

namespace Packing.GridPlacement

open Crossing Finset
open scoped Classical
variable {D n : ℕ} {P G J : Type} {bits : P → ℕ} [Group G] [Fintype G]
variable (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (step : J → G)
variable (input : P ≃ Fin n) (order : Fin (Fintype.card G) ≃ G)

/-- Public host with the exact paper block width, including empty positions at its end. -/
def publicGridSlots [Fintype J] (bits : P → ℕ) (slots : ℕ) (fit : n ≤ slots) (s h : ℕ) :
    Network D P bits where
  Site := G
  Edge := G × J
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src q := q.1
  dst q := q.1 * step q.2
  width _ := cableWidth G (endpointBudget slots s (Fintype.card G)) h
  attach p := order (leafSlot (Fintype.card_pos (α := G)) slots ((input p).castLE fit)).1
  position g := (position g).val
  in_ball g := (position g).property

variable (N : Network D P bits) (inject : Function.Injective N.attach) (slots : ℕ) (fit : n ≤ slots)

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredGrid
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r t pins link inner n : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge)

omit [Fintype Edge] in
theorem free_slots_le : r * publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

/-- Uniform public layout for the actual live fields. There are no public
ports for interior handoffs, sorter messages, zero clamps or trailing padding.
The address block width uses the entire r*n-slot envelope of Section 7.3. -/
noncomputable def wiredGrid {D : ℕ} (q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) :
    Network D (Fin r × Fin (publicWidth G)) (fun _ => 1) :=
  publicGridSlots position (step q (depth+2)) finProdFinEquiv order (fun _ => 1) (r*n) (free_slots_le G)
    (batchVolume n r) (q*(1+3*depth^3))

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Finset
open scoped Classical
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)
variable {m n s : ℕ} (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Ascending fine site names among the sites retained in this cell. -/
noncomputable def siteList : List {v : N.Site // cell v = c} := by
  let order := (Function.Embedding.subtype (fun v => cell v = c)).trans siteID
  letI := LinearOrder.lift' order order.injective
  exact List.ofFn ((Fintype.orderIsoFinOfCardEq _ rfl).toEquiv)

omit [Fintype P] in
@[simp] theorem siteList_length :
    (siteList N cell c siteID).length = Fintype.card {v : N.Site // cell v = c} := List.length_ofFn

omit [Fintype P] in
@[simp] theorem mem_siteList (v : {v : N.Site // cell v = c}) :
    v ∈ siteList N cell c siteID := by
  unfold siteList
  rw [List.mem_ofFn]
  exact Equiv.surjective _ v

variable (rules : ∀ v : {v : N.Site // cell v = c}, Rule N v.val)

/-- Each local factor occurs exactly once in the stored one-copy description. -/
noncomputable def factors : List Factor :=
  (siteList N cell c siteID).map (fun v => ruleFactor N cell c edgeID portID v (Fintype.equivFin _) (rules v))

theorem mapM_present {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.mapM f).isSome = true ↔ ∀ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x with
    | none => simp [List.mapM_cons,h,Option.pure_def]
    | some y =>
      cases hr : xs.mapM f with
      | none => simp_all [List.mapM_cons,Option.pure_def]
      | some ys => simp_all [List.mapM_cons,Option.pure_def]

end Packing.GridBoxes

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATypedBatchModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA
open RationalHitting.StackLanguage

/-- Set the independent outer cursor and constants for scanning seven-word tasks. -/
def setup : Code := .block [.constant 43 0, .constant 44 7, .constant 47 1]

/-- Fetch the seven actual parameters, then install the one-cell initializer's constants. -/
def fetch : Code := .block [
  .binary .mul 45 43 44, .binary .add 45 41 45, .load 2 45,
  .binary .add 45 45 47, .load 3 45,
  .binary .add 45 45 47, .load 4 45,
  .binary .add 45 45 47, .load 5 45,
  .binary .add 45 45 47, .load 6 45,
  .binary .add 45 45 47, .load 7 45,
  .binary .add 45 45 47, .load 46 45,
  .constant 0 0, .constant 1 1, .constant 18 2, .copy 8 40, .copy 20 6]

/-- Store the actual initializer outputs and advance the task cursor. -/
def publish : Code := .block [.binary .add 45 46 47, .store 45 5, .binary .add 45 45 47,
  .store 45 15, .binary .add 43 43 47]

/-- One physical task; the initializer is a fixed subprogram independent of the row. -/
def body : Code := .seq fetch (.seq CellPacket.initializer publish)

/-- The complete fixed scan of the current team's preparation tasks. -/
def scan : Code := .seq setup (.whileLt 43 42 body)

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketGeometryBoundaries
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

end CellPacketGeometry.Schema

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet

variable {E I Orig : Type} {s C : ℕ}

/-- The numeric report addresses come from the branch. The local prepass reads
their width from a public length-only table generated from the template. -/
def Template.reportWordCount (T : Template E I Orig s C) (c : Fin C) : ℕ :=
  1+((T.reports c).map fun row => 1+row.length).sum

end CellPacketGeometry.LiveWords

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

/-- Length-only cube, geometric directory, and physical receiving-bank dimensions. -/
structure Layout where
  /-- Secondary header placed by the geometry allocator. -/
  header : CubeHeaderInstall.Inputs
  /-- One fewer than the fixed cube dimension. -/
  n : ℕ
  /-- Physical base demand width. -/
  b : ℕ
  /-- Number of edge slots in the fixed identity. -/
  h : ℕ
  /-- Fixed library of cube selectors. -/
  K : ℕ
  /-- Fixed relative supply width. -/
  s : ℕ
  /-- Number of allocated packed cell rows. -/
  cells : ℕ
  /-- Number of geometric cable slots, including empty rows. -/
  cables : ℕ
  /-- Capacity for emitted data and shared-range descriptors. -/
  maxRows : ℕ
  /-- Number of actual communicating teams. -/
  teams : ℕ
  /-- Spacing between the physical cell-input banks. -/
  cellStride : ℕ

/-- Product alphabet cardinality. -/
def Layout.alphabet (l : Layout) := l.header.d^(l.n+1)

/-- The high-water word of the native packet bank, including unused trials. -/
def Layout.packetEnd (l : Layout) :=
  CubeHeaderInstall.bankStop l.header l.n (bankWidth l.n l.b l.h l.K l.s)

/-- Raw singleton bits begin after the row checker’s descriptor and its edge-digit workspace. -/
def Layout.singleBank (l : Layout) := l.packetEnd+8+l.h

/-- Address of the directory of local packet vertices. -/
def Layout.vertexBase (l : Layout) :=
  l.singleBank+l.alphabet^2*(l.header.blocks*(l.h*l.b))

/-- The directory reserves every packet candidate at each outer role and
every binary corner. The accepted traversal writes only owned, valid triples. -/
def Layout.vertexCap (l : Layout) :=
  l.header.d^2*Physical.Owned.packetTrials l.n l.header.d l.header.blocks*2^(l.n+1)

/-- Base of the native label chooser's six arrays, after the vertex triples. -/
def Layout.publicBase (l : Layout) := l.vertexBase+3*l.vertexCap

/-- Head pointers in the public sparse cable incidence lists. -/
def Layout.heads (l : Layout) := l.publicBase+l.cells

/-- Two four-word adjacency nodes per cable slot. -/
def Layout.nodes (l : Layout) := l.heads+l.cells

/-- Delivery totals at each actual receiving cell. -/
def Layout.demands (l : Layout) := l.nodes+8*l.cables

/-- Ordered-pair mean accumulators used in the label chooser. -/
def Layout.cableMean (l : Layout) := l.demands+l.cells

/-- One mean for incoming literal width per label. -/
def Layout.dataMean (l : Layout) := l.cableMean+l.alphabet^2

/-- Directed label-pair widths computed from the chosen labels and physical cables. -/
def Layout.widthBase (l : Layout) := l.dataMean+l.alphabet

/-- One ordinal within a directed pair per geometric cable. -/
def Layout.ordinalBase (l : Layout) := l.widthBase+l.alphabet^2

/-- Little-endian digit place values for each axis. -/
def Layout.powerBase (l : Layout) := l.ordinalBase+l.cables

/-- Team-load histogram starts after the powers. -/
def Layout.groupWeights (l : Layout) := l.powerBase+(l.n+1)

/-- Accumulated group weights for each team. -/
def Layout.teamTotals (l : Layout) := l.groupWeights+l.header.d

/-- Greedy owner numbers for each grouping symbol. -/
def Layout.ownerBase (l : Layout) := l.teamTotals+l.teams

/-- Classification and packet family index of every ordered pair of product labels. -/
def Layout.pairDirectory (l : Layout) := l.ownerBase+l.header.d

/-- Two-word rows giving each cell's assigned team and absolute physical bank. -/
def Layout.hostDirectory (l : Layout) := l.pairDirectory+3*l.alphabet^2

/-- Seven-word transmission rows begin after the physical receiving-cell directory. -/
def Layout.records (l : Layout) := l.hostDirectory+2*l.cells

/-- Pair views start after all four compiled routing-address arrays. -/
def Layout.pairBase (l : Layout) := TableLayout.reserveEnd l.records l.teams l.maxRows

/-- Each oriented group-pair view has room for its entire transmitted selector
prefix and the largest legal declared crossing suffix. -/
def Layout.pairStride (l : Layout) :=
  l.header.volume l.n (selectorWidth l.n l.K l.h)+l.header.cap+1

/-- First opaque receiving-cell bank. -/
def Layout.cellBank (l : Layout) := l.pairBase+l.header.d^2*l.pairStride

/-- First free address available for the static cube tables or subsequent tasks. -/
def Layout.stop (l : Layout) := l.cellBank+l.cells*l.cellStride

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedFlatOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Flat

open Crossing Shortening Adaptive CellAddresses

open scoped Classical

variable {k D M np : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} (b : ℕ)
    (p : Pack D (Port k P b) (width bits k b) R) (rows : p.layout.Edge ↪ Fin M)
    (portID : Port k P b ↪ Fin np) (v : p.layout.Site)

/-- The stable exterior port IDs expressed on flat leaf and port indices. -/
def portRows (ids : Port k P b ↪ Fin np) : Fin (k^b) × P ↪ Fin np :=
  (portEquiv k P b).symm.toEmbedding.trans ids

variable [Fintype P] [Fintype (Port k P b)]

end Packing.Inherited.Flat

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedReconstructionClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter
open Packing

/-- Combined certified time for placing the original descriptions and emitting all
private, literal and optional extra-pin candidates. The table writer visits empty
candidates as well. -/
def deliveryScanTicks (original teams sites : ℕ) :=
  (RoutingISA.PrivatePlacement.setup.slots+(original*15+1)) +
    (Directory.ISA.setup.slots+(Directory.ISA.candidate.slots+19)*(8*(teams*sites))+8)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedLayerFilter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m old np : ℕ} {K : Type*} {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Reading all live names in ascending rectangular ordinal produces exactly the
ordered local row list, including all zero-width real bands. -/
theorem filtered_names (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) :
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p edgeID portID v (index p edgeID portID v i)) := by
  let M := Fintype.card (Row old D np)
  let n := Fintype.card (LayerRow p v)
  let ids := fun i : Fin n => order (name p edgeID portID v (index p edgeID portID v i))
  let left := (List.finRange M).filter fun i => keep (order.symm i)
  have mono : StrictMono ids := fun i j h => (index_lt p edgeID portID v i j).2 h
  have mem (i : Fin M) : i ∈ left ↔ i ∈ List.ofFn ids := by
    simp only [left,List.mem_filter,List.mem_finRange,true_and,real,List.mem_ofFn]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(index p edgeID portID v).symm a,by
        simp only [ids,Equiv.apply_symm_apply,ha]⟩
    · rintro ⟨a,ha⟩
      exact ⟨index p edgeID portID v a,by rw [←ha]; simp [ids]⟩
  have dup : (List.ofFn ids).Nodup := List.nodup_ofFn.mpr mono.injective
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) dup).mpr mem
  have sortedFin : (List.finRange M).Pairwise (· ≤ ·) :=
    List.ofFn_id M ▸ (monotone_id : Monotone (id : Fin M → Fin M)).sortedLE_ofFn.pairwise
  have eqn : left = List.ofFn ids := perm.eq_of_pairwise' (sortedFin.filter _) mono.monotone.sortedLE_ofFn.pairwise
  change left.map order.symm = _
  rw [eqn,List.map_ofFn]
  simp only [ids,Function.comp_def,Equiv.symm_apply_apply]
  rfl

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchWiredWitness
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier ParseBatchTrees Prewire VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open scoped BigOperators Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    (G : Wiring R r t pins link inner n Edge) (d : Fin n)

/-- The exposed Boolean circuit with the team's actual interior references installed. -/
noncomputable abbrev wiredCircuit (trees : Frame (BatchPins n g n r d) Unit) :=
  Prewire.circuit (projection (Function.uncurry (source G))) (verifier d trees)

/-- The same named parse-count wires inside the new joint private input domain. -/
noncomputable abbrev wiredWeight (j : WeightSites n g r d) : Edge ⊕ (RawPin n g r d ⊕ AuxPin n g r d) :=
  .inr (weightedPin j)

/-- The concrete bounded-degree Boolean equality-fanout layout that is routed. -/
noncomputable abbrev wiredLayout (trees : Frame (BatchPins n g n r d) Unit) :=
  BooleanLayout.layout (wiredCircuit G d trees) (wiredWeight (Edge := Edge) d)

/-- Fine input network in the dimension of the selected deck embedding. -/
noncomputable abbrev wiredFine (D : ℕ) (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredLayout G d trees).network.inDimension D

omit [Fintype Edge] in
theorem slotFit : r*publicWidth G ≤ r*n :=
  Nat.mul_le_mul_left r ((Nat.le_add_right (publicWidth G) inner).trans G.fits)

variable (D q depth : ℕ)
    (order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2)))

/-- The explicitly prescribed cell of a fine site under the full processor-word block stride. -/
noncomputable abbrev finePlace (trees : Frame (BatchPins n g n r d) Unit) :=
  (wiredFine G d D trees).slotPlace finProdFinEquiv (wiredLayout G d trees).distinct_input_leaves order (r*n) (slotFit G)

/-- The certified routes, with their public width and deck diameter. -/
def WiredRoutes (trees : Frame (BatchPins n g n r d) Unit) : Type :=
  Routed (wiredFine G d D trees) (finePlace G d D q depth order trees)
    (step q (depth+2)) (inverse_letter q (depth+2))
    (endpointBudget (r*n) (batchVolume n r) (Fintype.card (Fin q → Deck (depth+2)))) (q*(1+3*depth^3))

/-- Exact pre-placement query identity for the named tree verifier. -/
def RawQueries (state : Fin g) (trees : Frame (BatchPins n g n r d) Unit) : Prop :=
  ∀ x : Fin r → Fin n → Bool, (queryLayout d trees).network.value
    ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight)) (fun ij _ => x ij.1 ij.2) =
    ∏ j, labelQuery d state (x j)

/-- Proof witness retaining the actual tree circuit and routes before any
private literal bits are installed. The original checker serves all raw query words. -/
def WiredWitness (state : Fin g) : Type :=
  {p : (trees : Frame (BatchPins n g n r d) Unit) × WiredRoutes G d D q depth order trees //
    RawQueries d state p.1 ∧ (wiredFine G d D p.1).bitVolume ≤ batchVolume n r}

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)

/-- The shared, unmodified tree verifier stored in the witness. -/
def trees : Frame (BatchPins n g n r d) Unit := W.val.1

/-- Its ordered Cayley paths and congestion certificate. -/
def route : WiredRoutes G d D q depth order W.trees := W.val.2

end WiredWitness

open Crossing.Network (degree_eq)

namespace WiredWitness

variable {G d D q depth order} {state : Fin g} (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

end WiredWitness
end Packing.DeckGrid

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

/-- One chronological piece-slot reference for each emitted scalar record word,
excluding the redundant count word of each piece. -/
def Template.recordSlots (T : Template E I Orig s C) : List (Fin s) :=
  (List.finRange s).flatMap fun i => List.replicate ((tape (T.format i)).length-1) i

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSubdivisionSlices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route

/-- Source-first endpoint choice of the subdivided local table, including self-loops. -/
noncomputable def endpoint (e : Incident N v) : Incident G (.inl v) :=
  if h : N.src e.val = v then ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩
  else ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩

omit [Fintype P] in
/-- The subdivided table always reads a word of exactly the old width. -/
@[simp] theorem endpoint_width (e : Incident N v) : (G).width (endpoint N route v e).val = N.width e.val := by
  unfold endpoint
  split <;> rfl

/-- An exterior port keeps its old name and attaches to the retained source site. -/
def attached (p : Attached N v) : Attached G (.inl v) := ⟨p.val,congrArg Sum.inl p.property⟩

/-- The actual new incident word used by the prior site table. -/
noncomputable def nextRow : Row N v → Row G (.inl v) :=
  Sum.map (endpoint N route v) (attached N route v)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One physical copy from a chosen endpoint word into its old site-local input slot. -/
noncomputable def slice (r : Row N v) : Slice :=
  ⟨localStart N oldID portID v r,localStart G newID portID (.inl v) (nextRow N route v r),width N v r⟩

theorem limits (r : Row N v) :
    (slice N route v oldID newID portID r).oldStart+width N v r ≤ incoming N v ∧
    (slice N route v oldID newID portID r).newStart+width N v r ≤ incoming G (.inl v) := by
  cases r with
  | inl e =>
    refine ⟨wireEnd_le N oldID portID v e,?_⟩
    change wireStart G newID portID (.inl v) (endpoint N route v e) + N.width e.val ≤ _
    rw [←endpoint_width N route v e]
    exact wireEnd_le G newID portID (.inl v) (endpoint N route v e)
  | inr p =>
    exact ⟨portEnd_le N oldID portID v p,portEnd_le G newID portID (.inl v) (attached N route v p)⟩

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end



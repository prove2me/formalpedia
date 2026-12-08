-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.booted_profile_publication
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:29:47.761416+00:00
-- url     : https://prove2.me/submissions/d64ef2e0-76b0-4018-84b1-1b8f2f55ccf9

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_81.hex_61.Def_BorderCalendar433D03
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_4a.hex_f9.Def_BorderPacket433D03
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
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

/-- The slot interval fits into its owning bank even for an empty supplied word. -/
theorem base_end_le (a : A) : base cell row width a + width a ≤ size cell width (cell a) := by
  simpa [base,size] using end_le_capacity row (fun t => if cell t = cell a then width t else 0) a

end DataSlabs
end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- With the consecutive initial-site slot allocation, all three passes together inspect
at most eight candidates per team and initial site, independently of the bit widths. -/
theorem Layout.candidates_le (d : Layout) (hb : 0 < d.block) (fields : d.fields ≤ 2)
    (room : d.processors*d.literal ≤ d.sites*d.block) (sites : d.processors ≤ d.sites)
    (entries : d.entries ≤ d.teams*d.sites) : d.candidates ≤ 8*(d.teams*d.sites) := by
  have hmul : (d.processors*(d.literal/d.block))*d.block ≤ d.sites*d.block := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans room
  have hpieces : d.processors*(d.literal/d.block+2) ≤ 3*d.sites := by
    have h := Nat.le_of_mul_le_mul_right hmul hb
    rw [Nat.mul_add]
    omega
  calc
    d.candidates = 2*d.entries + (d.teams*d.fields)*(d.processors*(d.literal/d.block+2)) := by
      unfold candidates; ring
    _ ≤ 2*(d.teams*d.sites) + (d.teams*2)*(3*d.sites) := Nat.add_le_add
      (Nat.mul_le_mul_left _ entries) (Nat.mul_le_mul (Nat.mul_le_mul_left _ fields) hpieces)
    _ = _ := by ring

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The compact table contains precisely the nonempty rows at publicly enumerated
candidate positions. -/
theorem Layout.mem_directory_iff (d : Layout) (pp lp : ℕ → ℕ × ℕ) (r : Row) :
    r ∈ d.directory pp lp ↔ ∃ i < d.candidates, d.row pp lp i = r ∧ 0 < r.width := by
  simp only [directory,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  aesop

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataKeys
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The row actually names the cell in the placement directory, and its receiving slot
plus the bit offset is the placed word base plus the logical lane. -/
theorem Layout.destinationKey_placement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (b : d.CandidateBit pp lp) :
    let x := d.destinationKey pp lp bounds b
    (d.row pp lp b.1).cell = (d.keyPlacement pp lp x.1).1 ∧
      (d.row pp lp b.1).slot+b.2.val = (d.keyPlacement pp lp x.1).2+x.2.val :=
  (Classical.choose_spec (slot_exists d bounds b.1 b.2.val ((width_eq d pp lp b.1) ▸ b.2.isLt))).2 pp lp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISANatural
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem readings_update {ι : Type*} [DecidableEq ι] {w : ℕ}
    (s : ι → Word w) (i : ι) (v : Word w) :
    readings (Function.update s i v) = Function.update (readings s) i v.val := by
  funext j
  by_cases h : j = i <;> simp [readings, h]

private theorem eval_addressOp {w : ℕ} {op : BinaryOp} (x y : Word w)
    (h : addressOpFits w op x.val y.val) :
    (op.eval x y).val = addressOp op x.val y.val ∧ ¬ ((op = .div ∨ op = .mod) ∧ y = 0) := by
  cases op <;> simp_all [addressOpFits, addressOp, BinaryOp.eval]
  · exact Nat.mod_eq_of_lt h
  · exact Fin.sub_val_of_le h
  · exact Nat.mod_eq_of_lt h
  · exact ⟨Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt), fun he => by simp [he] at h⟩
  · exact ⟨Nat.mod_eq_of_lt ((Nat.mod_lt _ h).trans y.isLt), fun he => by simp [he] at h⟩

/-- The unsigned, read-only straight-line evaluator executes on the physical bank
and true memory with at most one tick per code slot. Its returned word values
are exactly those of the unbounded interpretation. -/
theorem Code.runReadOnly {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧
      readings t = c.evalNat (readings pub) (readings m) (readings s) := by
  induction c generalizing s with
  | nop =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | constant d v =>
    refine ⟨_,_,Runs.localStep m rfl rfl,le_rfl,?_⟩
    rw [readings_update]
    simp only [evalNat, Fin.val_ofNat, Nat.mod_eq_of_lt safe]
  | publicWord d i | copy d i =>
    exact ⟨_,_,Runs.localStep m rfl rfl,le_rfl,readings_update ..⟩
  | load d a => exact ⟨_,_,Runs.load pub macros d a s m,le_rfl,readings_update ..⟩
  | binary op d x y =>
    obtain ⟨hv,hn⟩ := eval_addressOp (s x) (s y) safe
    refine ⟨_,Function.update s d (op.eval (s x) (s y)),Runs.localStep m (by rfl) (by simp [Code.atom, hn]),le_rfl,?_⟩
    rw [readings_update, hv]
    rfl
  | seq a b iha ihb =>
    obtain ⟨es,t,r,hc,hr⟩ := iha s safe.1
    obtain ⟨fs,u,r',hc',hu⟩ := ihb t (hr ▸ safe.2)
    refine ⟨_,u,r.seq r',?_,?_⟩
    · exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hc hc')
    · simpa only [Code.evalNat, ← hr] using hu
  | ifLt x y a b iha ihb =>
    by_cases guard : s x < s y
    · have hg : readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : ¬ readings s x < readings s y := guard
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifLt (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | ifEq x y a b iha ihb =>
    by_cases guard : s x = s y
    · have hg : readings s x = readings s y := congrArg Fin.val guard
      obtain ⟨es,t,r,hc,hr⟩ := iha s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_true] using hr
    · have hg : readings s x ≠ readings s y := fun he => guard (Fin.ext he)
      obtain ⟨es,t,r,hc,hr⟩ := ihb s (by simpa [safeReadOnly, hg] using safe)
      refine ⟨_,t,Runs.ifEq (by simpa [guard] using r),?_,?_⟩
      · change 1 + traceCost es ≤ 1 + a.slots + b.slots
        omega
      · simpa only [Code.evalNat, hg, ite_false] using hr
  | _ => exact safe.elim

/-- Protected register values survive address evaluation, independently of all
the loaded words and the path of the conditionals. -/
theorem Code.evalNat_protected (c : Code) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    {lo : ℕ} (hc : c.protects lo = true) (i : Reg) (hi : i.val < lo) :
    c.evalNat pub mem s i = s i := by
  induction c generalizing s with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha s ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.evalNat]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | constant d _ | publicWord d _ | copy d _ | binary _ d _ _ | load d _ =>
    have hd : lo ≤ d.val := of_decide_eq_true hc
    exact Function.update_of_ne (fun he => by subst i; omega) ..
  | _ => rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

variable {w : ℕ}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableState
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- Chronological trace costs add under sequential composition. -/
theorem cost_append (es fs : List (TeamRAM.Event w)) :
    traceCost (es ++ fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..

end RoutingISA.Transmission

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

/-- A list of store/increment instructions copies exactly the requested registers into
memory, preserving their values and advancing the cursor once per word. -/
theorem pushWords_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (rs : List Reg)
    (s : Bank w) (m : Memory w) (a : ℕ) (hc : s 20 = word w a) (hu : s 1 = 1)
    (hfit : a + rs.length < 2^w) (hreg : ∀ r ∈ rs, r ≠ 20) :
    ∃ es, Runs pub macros (pushWords rs) s m es
      (Function.update s 20 (word w (a+rs.length))) (putWords m a (rs.map s)) ∧
      traceCost es = 2*rs.length+1 := by
  induction rs generalizing s m a with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.map_nil, putWords, pushWords, ← hc, Function.update_eq_self]
    exact ⟨_, Runs.localStep m rfl rfl, rfl⟩
  | cons r rs ih =>
    simp only [List.length_cons] at hfit
    have ha : (s 20).val = a := hc ▸ word_val w a (by omega)
    let m' := Function.update m a (s r)
    let s' := Function.update s 20 (word w (a+1))
    have store := Runs.store pub macros 20 r s m
    rw [ha] at store
    have add : Runs pub macros (.binary .add 20 20 1) s m' [tick w] s' m' := by
      apply Runs.localStep _ rfl
      simp only [s',Code.atom,BinaryOp.eval,hc,hu,word_add,DiagonalResidueRAM.word_one]
      rfl
    have hs' : s' 1 = 1 := by simpa [s'] using hu
    obtain ⟨es,h,ct⟩ := ih s' m' (a+1) (Function.update_self ..) hs' (by omega)
      (fun v hv => hreg v (List.mem_cons_of_mem _ hv))
    have map_eq : rs.map s' = rs.map s := by
      apply List.map_congr_left
      intro v hv
      exact Function.update_of_ne (hreg v (List.mem_cons_of_mem _ hv)) ..
    have rend : Function.update s' 20 (word w (a+1+rs.length)) =
        Function.update s 20 (word w (a+(rs.length+1))) := by
      dsimp only [s']; rw [Function.update_idem]; congr 2; omega
    rw [rend, map_eq] at h
    exact ⟨_, .seq store (.seq add h), by
      change 1+(1+traceCost es) = 2*(rs.length+1)+1
      omega⟩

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

/-- The read-only setup computes all the loop sizes and points the writer at the
public output bank. Its starting candidate is zero. -/
theorem setup_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let t := setup.evalNat pub mem s
    Prepared (frameLayout pub mem) (frameField pub mem 64) (frameField pub mem 65) t ∧
      t 19 = 0 ∧ t 20 = frameField pub mem 8 ∧ t 21 = frameField pub mem 8 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp (config := { decide := true }) [setup, Code.block, Code.evalNat, readFrameFixed, addressOp,
      frameLayout, Layout.stride, Layout.candidates, Nat.mul_comm]

/-- The overlap fragment returns the actual start, end and saturated width. -/
theorem intersect_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let i := s 22/s 24+s 25
    let left := i*s 24
    let lo := max (s 22) left
    let hi := min (s 22+s 23) (left+s 24)
    intersection.evalNat pub mem s =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update s 26 i) 27 left) 28 lo) 30 (left+s 24)) 29 hi) 38
          (if hi < lo then s 0 else hi-lo) := by
  dsimp only
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, addressOp,
      left, right, max_def_lt, min_def_lt', Function.update_comm (show (29 : Reg) ≠ 30 by decide),
      Function.update_idem] <;> split <;> simp_all

/-- Every seven-word candidate calculated by the public machine agrees with the
corresponding private-tail or live-site intersection, including zero-width candidates. -/
theorem candidate_eval {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (h : Prepared d p l s) :
    result (candidate.evalNat pub mem s) = d.row (placement mem p) (placement mem l) (s 19) := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries <;>
    simp (config := { decide := true }) [candidate, Code.block, Code.evalNat, privateCandidate,
      liveCandidate, intersect_eval, getPlacement, addressOp, result, Layout.row, Layout.privateRow,
      Layout.liveRow, placement, slice, priv, h0,h1,h2,h4,h5,h7,h8,h9,h10,h11,h12,h13,
      h14,h15,h16,h17] <;> omega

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

/-- Each populated record occupies seven words; a skipped record occupies zero. -/
theorem output_length (w : ℕ) (r : Row) : (output w r).length = if r.width = 0 then 0 else 7 := by
  by_cases h : r.width = 0 <;> simp [output,h,Row.words]

private theorem prepared_congr {d : Layout} {p l : ℕ} {s t : Reg → ℕ} (h : Prepared d p l s)
    (ht : ∀ i : Reg, i.val ≤ 18 → t i = s i) : Prepared d p l t := by
  rcases h with ⟨hc,hs,hb,hd⟩
  constructor <;> simp (config := { decide := true }) [ht,hc,hs,hb,hd]

private theorem result_words (s : Bank w) :
    [32,33,34,35,36,37,38].map s = (result (readings s)).words.map (word w) := by
  simp [result,Row.words,readings,word]

/-- Execute a single candidate, skipping it if its width vanishes. The candidate counter
advances in both cases, but the output address advances only on a populated row. -/
theorem rowStep_runs {d : Layout} {p l : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : ℕ) (prepared : Prepared d p l (readings s))
    (ptr : (s 20).val = a) (room : a+7 < 2^w) (next : (s 19).val+1 < 2^w)
    (safe : candidate.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
    ∃ es t, Runs pub macros rowStep s m es t (putWords m a (output w row)) ∧
      traceCost es ≤ candidate.slots+18 ∧ Prepared d p l (readings t) ∧
      (t 19).val = (s 19).val+1 ∧ (t 20).val = a+(output w row).length ∧ t 21 = s 21 := by
  let row := d.row (placement (readings m) p) (placement (readings m) l) (s 19).val
  obtain ⟨es,u,hcalc,hcost,hu⟩ := candidate.runReadOnly pub macros m s safe
  have hlow (i : Reg) (hi : i.val < 22) : u i = s i := by
    apply Fin.ext
    exact (congrFun hu i).trans (candidate.evalNat_protected _ _ _ (by decide : candidate.protects 22 = true) i hi)
  have hres : result (readings u) = row :=
    (congrArg result hu).trans (candidate_eval _ _ _ prepared)
  have hzero : (u 0).val = 0 := (congrArg Fin.val (hlow 0 (by decide))).trans prepared.constants.1
  have hone : u 1 = 1 := by
    have h : (u 1).val = 1 := (congrArg Fin.val (hlow 1 (by decide))).trans prepared.constants.2.1
    apply Fin.ext
    simpa only [Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < 2^w)] using h
  have hptr : u 20 = word w a := Fin.ext (by rw [hlow _ (by decide),ptr,word_val w a (by omega)])
  have hw : (u 38).val = row.width := congrArg Row.width hres
  let branch : Code := .ifLt 0 38 (pushWords [32,33,34,35,36,37,38]) .nop
  have emit : ∃ fs v, Runs pub macros branch u m fs v (putWords m a (output w row)) ∧
      traceCost fs ≤ 16 ∧ (∀ i : Reg, i ≠ 20 → v i = u i) ∧
      (v 20).val = a+(output w row).length := by
    by_cases hz : row.width = 0
    · have guard : ¬ u 0 < u 38 := by change ¬ (u 0).val < (u 38).val; omega
      have r := Runs.ifLt (pub := pub) (macros := macros) (s := u) (m := m) (x := 0) (y := 38) (a := pushWords [32,33,34,35,36,37,38]) (b := .nop)
        (by simpa only [guard,ite_false] using (Runs.localStep (pub := pub) (macros := macros)
          (c := .nop) (s := u) m rfl rfl))
      refine ⟨[tick w,tick w],u,?_,by change 2 ≤ 16; decide, fun _ _ => rfl,?_⟩
      · simpa [branch,output,hz,putWords] using r
      · simpa [output,hz] using (congrArg Fin.val (hlow 20 (by decide))).trans ptr
    · have guard : u 0 < u 38 := by change (u 0).val < (u 38).val; omega
      obtain ⟨fs,run,ct⟩ := pushWords_runs pub macros [32,33,34,35,36,37,38] u m a hptr hone room (by decide)
      have words : [32,33,34,35,36,37,38].map u = output w row := by
        rw [result_words,hres,output,ite_eq_right hz]
      rw [words] at run
      refine ⟨_,_,Runs.ifLt (by simpa only [guard,ite_true] using run),?_,
        fun i hi => Function.update_of_ne hi ..,?_⟩
      · change 1+traceCost fs ≤ 16
        simp only [List.length_cons,List.length_nil] at ct
        omega
      · rw [Function.update_self,output_length,ite_eq_right hz]
        exact word_val w (a+7) room
  obtain ⟨fs,v,r,hc,hkeep,hv⟩ := emit
  let m' := putWords m a (output w row)
  let t := Function.update v 19 (v 19 + v 1)
  have advance : Runs pub macros (.binary .add 19 19 1) v m' [tick w] t m' := Runs.localStep _ rfl rfl
  have keep (i : Reg) (hi : i.val ≤ 18) : t i = s i := by
    have h19 : i ≠ 19 := by intro e; subst i; omega
    have h20 : i ≠ 20 := by intro e; subst i; omega
    exact (Function.update_of_ne h19 ..).trans ((hkeep i h20).trans (hlow i (by omega)))
  refine ⟨_,t,.seq hcalc (.seq r advance),?_,prepared_congr prepared (fun i hi => congrArg Fin.val (keep i hi)),?_,?_,?_⟩
  · rw [show traceCost (es ++ (fs ++ [tick w])) = traceCost es + (traceCost fs + 1) by
      simp only [traceCost,VPVNP.RAMBuckets.cost_append]; rfl]
    omega
  · rw [show t 19 = v 19+v 1 from Function.update_self .., hkeep 19 (by decide), hkeep 1 (by decide),
      hlow 19 (by decide), hone, Fin.val_add]
    simp only [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),Nat.mod_eq_of_lt next]
  · simpa [t] using hv
  · change Function.update v 19 (v 19+v 1) 21 = s 21
    rw [Function.update_of_ne (by decide : (21:Reg) ≠ 19),hkeep 21 (by decide),hlow 21 (by decide)]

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

private theorem intersection_safe_iff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    intersection.safeReadOnly w pub mem s ↔ EndpointsFit w (s 22) (s 23) (s 24) (s 25) := by
  have iff : ∀ a b c e, EndpointsFit w a b c e ↔ 0 < c ∧ a/c+e < 2^w ∧
      a+b < 2^w ∧ (a/c+e)*c+c < 2^w := fun a b c e =>
    ⟨fun h => ⟨h.positive,h.index,h.fieldEnd,h.blockEnd⟩,fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3,h4⟩⟩
  by_cases left : s 22 < (s 22/s 24+s 25)*s 24 <;>
    by_cases right : (s 22/s 24+s 25)*s 24+s 24 < s 22+s 23 <;>
    simp (config := { decide := true }) [intersection, Code.block, Code.evalNat, Code.safeReadOnly,
      addressOpFits,addressOp,left,right,iff] <;> omega

private theorem componentFits {x y base cap : ℕ} (h : base+(x+y)*2+1 < cap) : x < cap := by omega

/-- A finite list of ordinary coordinate inequalities certifies each candidate's
actual fixed-word computation, including all subtractions and Euclidean divisors. -/
theorem candidate_safe {w : ℕ} {d : Layout} {p l : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) (h : Prepared d p l s) (hp : 0 < d.processors) (hf : 0 < d.fields)
    (hrow : if s 19 < 2*d.entries then LayoutFitsPrivate d w p (placement mem p) (s 19)
      else LayoutFitsLive d w l (placement mem l) (s 19)) :
    candidate.safeReadOnly w pub mem s := by
  rcases h with ⟨⟨h0,h1,h2⟩,⟨h3,h4,h5,h6,h7,h8,h9,h10⟩,⟨h11,h12⟩,⟨h13,h14,h15,h16,h17,h18⟩⟩
  by_cases priv : s 19 < 2*d.entries
  · simp only [priv,ite_true,LayoutFitsPrivate,placement] at hrow
    obtain ⟨he,ha,ho,hd⟩ := hrow
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,privateCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h15,h4,h5,h9,h1,h2,h11,hp,intersect_eval,getPlacement,
      intersection_safe_iff,room]
    omega
  · simp only [priv,ite_false,LayoutFitsLive,placement] at hrow
    obtain ⟨he,ha,hd⟩ := hrow
    have hx := componentFits ha
    have room := he
    rcases he with ⟨hb,hi,hs,hl⟩
    simp (config := { decide := true }) [candidate,liveCandidate,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOpFits,addressOp,priv,h13,h14,h8,h10,h4,h16,h17,h5,h7,h1,h2,h12,hp,hf,intersect_eval,
      getPlacement,intersection_safe_iff,room]
    repeat' apply And.intro
    all_goals omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem placement_putWords {w : ℕ} (m : Memory w) (a base : ℕ) (xs : List (Word w))
    (h : a+xs.length ≤ base) :
    placement (readings (putWords m a xs)) base = placement (readings m) base := by
  funext j
  simp only [placement,readings]
  rw [putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2)),
    putWords_outside _ _ _ _ (Or.inr (by omega : a+xs.length ≤ base+j*2+1))]

/-- Scanning a suffix from a populated prefix emits its live rows exactly in order. Its
cost is linear in the number of public candidates even when the rows carry many bits. -/
theorem scan_runs (d : Layout) (pb lb : ℕ) (pp lp : ℕ → ℕ × ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (i n : ℕ) (hindex : i+n = d.candidates)
    (positive : 0 < d.processors ∧ 0 < d.fields)
    (fits : ∀ j < d.candidates, if j < 2*d.entries then LayoutFitsPrivate d w pb pp j
      else LayoutFitsLive d w lb lp j)
    (s : Bank w) (m : Memory w) (a : ℕ) (h : Prepared d pb lb (readings s))
    (hi : (s 19).val = i) (ha : (s 20).val = a)
    (hp : placement (readings m) pb = pp) (hl : placement (readings m) lb = lp)
    (bounds : a+7*n < 2^w ∧ a+7*n ≤ pb ∧ a+7*n ≤ lb) :
    let words := stream (d.row pp lp) w i n
    ∃ es t, Runs pub macros (.whileLt 19 18 rowStep) s m es t (putWords m a words) ∧
      traceCost es ≤ (candidate.slots+19)*n+1 ∧ (t 20).val = a+words.length ∧ t 21 = s 21 := by
  induction n generalizing i a s m with
  | zero =>
    have endLoop : ¬ s 19 < s 18 := by
      change ¬ (s 19).val < (s 18).val
      have last : (s 18).val = d.candidates := h.derived.2.2.2.2.2
      omega
    exact ⟨_,s,.whileDone endLoop,le_rfl,by simpa [stream] using ha,rfl⟩
  | succ n ih =>
    let row := d.row pp lp i
    let first := output w row
    have size : first.length ≤ 7 := by rw [show first = output w row by rfl,output_length]; split <;> decide
    have lt : i < d.candidates := by omega
    have hn : d.candidates < 2^w := (h.derived.2.2.2.2.2 ▸ (s 18).isLt)
    have go : s 19 < s 18 := by
      change (s 19).val < (s 18).val
      rw [hi,show (s 18).val = d.candidates from h.derived.2.2.2.2.2]
      exact lt
    have valid := candidate_safe (readings pub) (readings m) (readings s) h positive.1 positive.2
      (by simpa only [readings,hi,hp,hl] using fits i lt)
    obtain ⟨es,t,run,ct,stable,next,ptr,h21⟩ :=
      rowStep_runs pub macros s m a h ha (by omega) (by omega) valid
    simp only [hp,hl,hi] at run next ptr
    let m' := putWords m a first
    have hp' : placement (readings m') pb = pp := (placement_putWords m a pb first (by omega)).trans hp
    have hl' : placement (readings m') lb = lp := (placement_putWords m a lb first (by omega)).trans hl
    obtain ⟨fs,z,loop,ft,addr,end21⟩ := ih (i+1) (by omega) t m' (a+first.length) stable
      next ptr hp' hl' (by omega)
    let words := stream (d.row pp lp) w (i+1) n
    have join : stream (d.row pp lp) w i (n+1) = first ++ words := by
      simp only [stream,List.range'_succ,List.flatMap_cons,first,row,words]
    refine ⟨tick w :: (es++fs),z,?_,?_,?_,end21.trans h21⟩
    · rw [join,putWords_append]
      exact .whileStep go run loop
    · change 1+traceCost (es++fs) ≤ (candidate.slots+19)*(n+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Nat.mul_succ]
      omega
    · rw [join,List.length_append]
      simpa [words,Nat.add_assoc] using addr

/-- Expanding the completed compact directory gives exactly the native word stream. -/
theorem stream_directory (d : Layout) (pp lp : ℕ → ℕ × ℕ) (w : ℕ) :
    stream (d.row pp lp) w 0 d.candidates =
      (d.directory pp lp).flatMap fun r => r.words.map (DiagonalResidueRAM.word w) := by
  simp only [stream,← List.range_eq_range',Layout.directory]
  generalize List.range d.candidates = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    by_cases h : (d.row pp lp j).width = 0 <;>
      simpa [List.flatMap_cons,List.map_cons,output,h,Nat.pos_iff_ne_zero] using ih

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word word_val)

private theorem readFrame_fit {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,addressOpFits]
  omega

/-- It suffices to fit the frame, the total candidate count and the full processor
stride. This ensures all intermediate loop-counter products fit as well. -/
theorem setup_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    let d := frameLayout pub mem
    0 < d.teams → 0 < d.processors → 0 < d.block →
    pub 0 + 70 < 2^w → d.candidates < 2^w → d.stride < 2^w →
    setup.safeReadOnly w pub mem s := by
  intro d ht hr hg hframe hc hs
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  let count := d.teams*d.processors*d.fields
  let pieces := d.literal/d.block+2
  have hcount : 0 < count := by dsimp [count]; positivity
  have hpieces : 0 < pieces := Nat.zero_lt_succ _
  have one := Nat.le_mul_of_pos_right count hpieces
  have two := Nat.le_mul_of_pos_left pieces hcount
  have three := Nat.le_mul_of_pos_right (d.teams*d.processors) hf
  have four := Nat.le_mul_of_pos_left d.fields (Nat.mul_pos ht hr)
  have five := Nat.le_mul_of_pos_left d.literal hf
  dsimp only [count,pieces,d,frameLayout,Layout.candidates,Layout.stride] at *
  simp (config := { decide := true }) [setup,Code.block,Code.safeReadOnly,Code.evalNat,readFrameFixed,
    readFrame_fit,addressOpFits,addressOp]
  repeat' apply And.intro
  all_goals first | omega | (intro hw; subst w; simp at hframe)

/-- Publish the final count into the real frame word 9. The preceding loop advanced its
cursor by exactly seven words for each populated row. -/
theorem finish_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base rows : ℕ) (hstart : (s 21).val = base)
    (hend : (s 20).val = base+7*rows) (hframe : (pub 0).val+9 < 2^w) :
    ∃ es t, Runs pub macros finish s m es t
      (Function.update m ((pub 0).val+9) (word w rows)) ∧ traceCost es ≤ 7 := by
  have safe : finishCalc.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [finishCalc,Code.safeReadOnly,Code.evalNat,Code.block,
      addressOp,addressOpFits,readings,hstart,hend]
    omega
  obtain ⟨es,t,run,ct,values⟩ := finishCalc.runReadOnly pub macros m s safe
  have addr : (t 62).val = (pub 0).val+9 := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp] using congrFun values 62
  have value : (t 40).val = rows := by
    simpa (config := { decide := true }) [finishCalc,Code.block,Code.evalNat,readings,addressOp,
      hstart,hend] using congrFun values 40
  have wordValue : t 40 = word w rows := Fin.ext (value.trans (word_val w rows (value ▸ (t 40).isLt)).symm)
  have store := Runs.store pub macros 62 40 t m
  rw [addr,wordValue] at store
  refine ⟨_,_,run.seq store,?_⟩
  rw [show traceCost (es++_) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
  change traceCost es ≤ 6 at ct
  omega

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Fixed-state evaluation of a public field read through scratch registers 62 and 63. -/
theorem readFrame_fixedEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- A public field read fits whenever its frame address fits. -/
theorem readFrame_fixedSafe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Every valid flat cursor addresses a word inside the physical processor region. -/
theorem livePinAddress_lt (L : Layout) {x : ℕ} (hx : x < L.count) :
    livePinAddress L.teams L.literal L.link x < L.processors * L.stride := by
  change x < L.processors * L.literal at hx
  have hl : 0 < L.literal := Nat.pos_of_ne_zero (by
    intro h
    simp [h] at hx)
  have hq : x / L.literal < L.processors := (Nat.div_lt_iff_lt_mul hl).2 hx
  rw [livePinAddress_layout]
  calc
    _ < x / L.literal * L.stride + L.stride := by
      have hr := Nat.mod_lt x hl
      unfold Layout.stride
      omega
    _ = (x / L.literal + 1) * L.stride := by rw [Nat.add_mul, one_mul]
    _ ≤ L.processors * L.stride := Nat.mul_le_mul_right _ hq

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Placing both scratch intervals after the processor inputs, in either disjoint order,
suffices for preservation of every live input. -/
theorem Separated.of_intervals (L : Layout) (hi : L.processors * L.stride ≤ L.ibase)
    (hh : L.processors * L.stride ≤ L.hbase)
    (disjoint : L.ibase + L.count ≤ L.hbase ∨ L.hbase + L.width ≤ L.ibase) : Separated L := by
  constructor
  · intro x hx y _ hy
    have := hy.2
    omega
  · intro x hx _ y _
    have := livePinAddress_lt L hx
    omega
  · intro x hx _ y _ _
    have := livePinAddress_lt L hx
    omega

/-- All physical slots of the substituted array are initialized, including the zero padding. -/
theorem preparedMemory_substitute (L : Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Separated L) {k x : ℕ} (hk : k ≤ L.count) (hx : x < k) :
    preparedMemory L guess m k (L.ibase+x) =
      (if L.active x then Fin.ofNat _ (guess x).toNat else 0) := by
  classical
  induction k with
  | zero => omega
  | succ k ih =>
    rw [preparedMemory]
    by_cases he : x=k
    · subst x
      by_cases h : L.active k <;> simp [nextMemory, h]
    · rw [nextMemory_other L _ _ k _ (by omega) (sep.scratch x (by omega) k (by omega))]
      exact ih (by omega) (by omega)

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

/-- The supplied-count array survives all writes by the placement pass. -/
theorem Layout.Image.supplied_eq {l : Layout} {before mem : ℕ → ℕ} {i w c : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i ≤ l.entries) (hc : c < l.cells) :
    mem (l.supplied+c) = before (l.supplied+c) := by
  apply image.outside
  · intro j hj
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  · left; dsimp only [Layout.scratch]; omega

private theorem prefix_next (owner : ℕ → ℕ) (desc i c : ℕ) :
    prefixCounts owner desc (i+1) c = prefixCounts owner desc i c + if owner i=c then desc else 0 :=
  Finset.sum_range_succ ..

/-- The two stores extend the exact placement image by one original site. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {i w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i < l.entries) :
    let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    l.Image before (i+1) (Function.update (Function.update mem (l.raw+2*i+1)
      (before (l.supplied+c)+l.gap+n)) (l.scratch+c) (n+l.desc)) := by
  intro c n
  have hc : c < l.cells := fit.owners i hi
  have sep {j b : ℕ} (hj : j < l.entries) (hb : b < l.cells) : l.raw+2*j+1 ≠ l.scratch+b := by
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  constructor
  · intro b hb
    rw [prefix_next]
    by_cases eq : c=b
    · subst b
      rw [Function.update_self,ite_eq_left (show l.owner before i = c from rfl)]
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega : l.scratch+b ≠ l.scratch+c),
        Function.update_of_ne (sep hi hb).symm,image.counters b hb]
      exact (Nat.add_zero _).symm
  · intro j hj
    rw [Function.update_of_ne (sep (by omega : j < l.entries) hc)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [Function.update_of_ne (by omega : l.raw+2*j+1 ≠ l.raw+2*i+1)]
      exact image.slots j hj
    · exact Function.update_self ..
  · intro x notSlot notCounter
    rw [Function.update_of_ne (by omega : x ≠ l.scratch+c),Function.update_of_ne (notSlot i i.lt_succ_self)]
    exact image.outside x (fun j hj => notSlot j (hj.trans i.lt_succ_self)) notCounter

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PrivatePlacementProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

set_option maxHeartbeats 1200000 in
private theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (h : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros setup s m setup.slots (state l (readings m) 0) := by
  have hp : readings pub 0 = l.frame := frame
  have read (d : Reg) (f : Word 8) (z : NatState) (small : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.frame; omega)
  obtain ⟨⟨hraw,hn,hd⟩,⟨hinc,hc,hm⟩,hgap⟩ := h
  have hcap := fit.base
  dsimp only [Layout.scratch,Layout.supplied] at hcap
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,addressOpFits,addressOp,hinc,hc,hm,
      read _ _ _ (by decide : (64 : Word 8).val ≤ 92),read _ _ _ (by decide : (66 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (69 : Word 8).val ≤ 92),read _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (92 : Word 8).val ≤ 92),
      read _ _ _ (by decide : (11 : Word 8).val ≤ 92),read _ _ _ (by decide : (7 : Word 8).val ≤ 92)]
    have := fit.control
    have := fit.frame
    have hw : w ≠ 0 := by rintro rfl; simp at this
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  have img : l.Image (readings m) 0 (readings m) := ⟨by simpa [prefixCounts] using zero,by simp,by simp⟩
  simpa (config := {decide := true}) [state,ready,setup,Code.block,Code.fixedEval,Code.evalNat,
    readFrame_fixedEval,NatState.ofWords,hp,addressOp,hraw,hn,hd,hinc,hc,hm,hgap,Layout.scratch,Layout.supplied] using img

set_option maxHeartbeats 1200000 in
private theorem run_step {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.entries)
    (s : Bank w) (m : Memory w) (hs : state l before i (.ofWords s m)) :
    BoundedRun pub macros step s m step.slots (state l before (i+1)) := by
  let z := NatState.ofWords s m
  change state l before i z at hs
  obtain ⟨hr,idx,img⟩ := hs
  obtain ⟨one,two,raw,entries,desc,supplied,scratch,gap⟩ := hr
  let c := l.owner before i
  let n := prefixCounts (l.owner before) l.desc i c
  have owner : z.mem (l.raw+2*i) = c := img.owner_eq fit hi
  have hc : c < l.cells := fit.owners i hi
  have total : z.mem (l.supplied+c) = before (l.supplied+c) := img.supplied_eq fit hi.le hc
  have seen : z.mem (l.scratch+c) = n := img.counters c hc
  obtain ⟨slotFit,nextFit⟩ := fit.values i hi
  change before (l.supplied+c)+l.gap+n < 2^w at slotFit
  change n+l.desc < 2^w at nextFit
  have rawFit := fit.raw
  have countsFit := fit.counts
  have totalFit : l.supplied+c < 2^w := by dsimp only [Layout.scratch] at countsFit; omega
  have safe : step.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen]
    omega
  apply (step.runFixed pub macros s m safe).mono le_rfl
  rintro u rfl
  have stable (r : Reg) (h : r.val < 10) := step.fixedEval_protected (readings pub) z (by decide) r h
  refine ⟨?_,?_,?_⟩
  · exact ⟨(stable 1 (by decide)).trans one,(stable 2 (by decide)).trans two,
      (stable 3 (by decide)).trans raw,(stable 4 (by decide)).trans entries,
      (stable 5 (by decide)).trans desc,(stable 6 (by decide)).trans supplied,
      (stable 7 (by decide)).trans scratch,(stable 9 (by decide)).trans gap⟩
  · change (step.fixedEval (readings pub) z).reg 10 = i+1
    simp (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,one,idx]
  · change l.Image before (i+1) (step.fixedEval (readings pub) z).mem
    simpa (config := {decide := true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      one,two,raw,desc,supplied,scratch,gap,idx,owner,total,seen] using img.step fit hi

/-- Starting at an arbitrary register bank with the geometry publisher's zero counters,
the actual pass writes the complete ordered private placement and returns within a
fixed setup charge plus fifteen ticks per original site and the exit guard. -/
theorem run_program {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (frame : (pub 0).val = l.frame) (fields : l.Fields (readings m))
    (zero : ∀ c < l.cells, readings m (l.scratch+c) = 0) :
    BoundedRun pub macros program s m (setup.slots + (l.entries*15+1))
      (fun z => l.Image (readings m) l.entries z.mem) := by
  apply (run_setup pub macros l s m fit frame fields zero).seq
  intro u mu init
  apply (run_counted_loop pub macros 10 4 step l.entries step.slots (state l (readings m))
    (fun _ _ h => ⟨h.2.1,h.1.2.2.2.1⟩) (fun _ hi b v h => run_step pub macros l _ fit hi b v h)
    0 (Nat.zero_le _) u mu init).mono
  · simp only [Nat.sub_zero]; exact le_rfl
  · exact fun _ h => h.2.2

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (word)

/-- No hidden padding or record separator intervenes between the seven-word rows. -/
theorem encodeRows_length (w : ℕ) (rows : List Row) :
    (encodeRows w rows).length = 7*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    change ((r.words.map (word w)) ++ encodeRows w rs).length = 7*(rs.length+1)
    rw [List.length_append,List.length_map,ih]
    change 7+7*rs.length = _
    omega

/-- Given the reconstructed placements and word room, the actual fixed RAM table returns
the complete seven-word directory and its count. There is one constant number of native
ticks per candidate, including the empty candidates and terminal loop test. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let d := frameLayout (readings pub) (readings m)
    let f := frameField (readings pub) (readings m)
    let pp := placement (readings m) (f 64)
    let lp := placement (readings m) (f 65)
    let rows := d.directory pp lp
    0 < d.teams → 0 < d.processors → 0 < d.block →
    (pub 0).val+70 < f 8 → d.stride < 2^w → f 8+7*d.candidates < 2^w →
    f 8+7*d.candidates ≤ f 64 → f 8+7*d.candidates ≤ f 65 →
    (∀ i < d.candidates, if i < 2*d.entries then LayoutFitsPrivate d w (f 64) pp i
      else LayoutFitsLive d w (f 65) lp i) →
    ∃ es t, Runs pub macros program s m es t (publish m (pub 0).val (f 8) rows) ∧
      traceCost es ≤ setup.slots + (candidate.slots+19)*d.candidates + 8 := by
  intro d f pp lp rows ht hr hb before stride room hpb hlb fits
  have safe := setup_safe (w := w) (readings pub) (readings m) (readings s) ht hr hb (by
    change (pub 0).val+70 < 2^w
    omega) (by change d.candidates < 2^w; omega) stride
  obtain ⟨es,u,hsetup,ct,values⟩ := setup.runReadOnly pub macros m s safe
  have ready := setup_eval (readings pub) (readings m) (readings s)
  rw [← values] at ready
  obtain ⟨prepared,hi,ha,base⟩ := ready
  have hf : 0 < d.fields := Nat.zero_lt_succ _
  obtain ⟨fs,v,loop,ft,ptr,end21⟩ := scan_runs d (f 64) (f 65) pp lp pub macros 0
    d.candidates (Nat.zero_add _) ⟨hr,hf⟩ fits u m (f 8) prepared hi ha rfl rfl ⟨room,hpb,hlb⟩
  have eq : stream (d.row pp lp) w 0 d.candidates = encodeRows w rows :=
    stream_directory d pp lp w
  rw [eq] at loop ptr
  rw [encodeRows_length] at ptr
  have vbase : (v 21).val = f 8 := (congrArg Fin.val end21).trans base
  obtain ⟨gs,t,finishRun,gt⟩ := finish_runs pub macros v (putWords m (f 8) (encodeRows w rows))
    (f 8) rows.length vbase ptr (by omega)
  refine ⟨_,_,.seq hsetup (.seq loop finishRun),?_⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

/-- The populated count and every occupied output address can be read by the next stage. -/
theorem publish_read {w : ℕ} (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) :
    publish m frame base rows (frame+9) = word w rows.length ∧
      ∀ i : Fin (encodeRows w rows).length, publish m frame base rows (base+i) = (encodeRows w rows)[i] := by
  refine ⟨Function.update_self ..,fun i => ?_⟩
  rw [publish,Function.update_of_ne (by omega : base+i.val ≠ frame+9)]
  exact putWords_read ..

end Packing.Directory.ISA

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

private theorem poly_bound (B : ℕ) :
    2*B^2+B ≤ wordBound B ∧ (2*B^2+B)*B + 2*B ≤ wordBound B ∧
    B+(B^2+(2*B^2+B))*2+1 ≤ wordBound B ∧ 2*B^2+B+B ≤ wordBound B := by
  unfold wordBound
  repeat' apply And.intro
  all_goals nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]

private theorem geometry_bound {w B start len block step : ℕ} (hstart : start ≤ 2*B^2)
    (hlen : len ≤ B) (hb : 0 < block) (hblock : block ≤ B) (hstep : step ≤ B)
    (room : wordBound B < 2^w) :
    EndpointsFit w start len block step ∧
      B + max start ((start/block+step)*block) < 2^w ∧ start/block+step ≤ 2*B^2+B := by
  have hi := Nat.add_le_add ((Nat.div_le_self start block).trans hstart) hstep
  have hl := Nat.mul_le_mul hi hblock
  obtain ⟨hp,hq,_,_⟩ := poly_bound B
  refine ⟨⟨hb,hi.trans_lt (hp.trans_lt room),?_,?_⟩,?_,hi⟩ <;> omega

/-- The test used by the native traversal follows for every candidate from one
quartic address bound. There is no hypothesis about an execution or a trace. -/
theorem candidates_fit {d : Layout} {w B pb lb : ℕ} {pp lp : ℕ → ℕ × ℕ}
    (size : Sizes d pb lb pp lp B) (tailPos : 0 < d.literal/2) (blockPos : 0 < d.block)
    (room : wordBound B < 2^w) (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have hI := hi.le.trans size.candidates
  obtain ⟨_,_,address,_⟩ := poly_bound B
  by_cases h : i < 2*d.entries
  · rw [ite_eq_left h]
    let j := i/2
    let start := j*d.description
    have hj : j ≤ B := (Nat.div_le_self ..).trans hI
    have hs : start ≤ 2*B^2 := by
      have := Nat.mul_le_mul hj size.description
      dsimp only [start]; rw [sq]; omega
    have ht : d.literal/2 ≤ B := (Nat.div_le_self ..).trans size.literal
    obtain ⟨ends,off,_⟩ := geometry_bound hs size.description tailPos ht ((Nat.mod_le i 2).trans hI) room
    have a : pb+j*2+1 < 2^w := by
      have hp := size.bases.1
      omega
    have hd := size.offsets.1 j hj
    have hl := size.literal
    exact ⟨ends,a,(Nat.add_le_add_right hl _).trans_lt off,(Nat.add_le_add_right hd _).trans_lt off⟩
  · rw [ite_eq_right h]
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let u := j/k
    let a := u/d.fields
    let t := a/d.processors
    let p := a%d.processors
    let f := u%d.fields
    let start := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%k
    let entry := t*d.sites+site
    have hj : j ≤ B := (Nat.sub_le ..).trans hI
    have hu : u ≤ B := (Nat.div_le_self ..).trans hj
    have ha : a ≤ B := (Nat.div_le_self ..).trans hu
    have ht : t ≤ B := (Nat.div_le_self ..).trans ha
    have hproc : p ≤ B := (Nat.mod_le ..).trans ha
    have hf : f ≤ B := (Nat.mod_le ..).trans hu
    have hstart : start ≤ 2*B^2 := by
      have hl := Nat.mul_le_mul hproc size.stride
      have hr := Nat.mul_le_mul hf size.extraStart
      dsimp only [start]; rw [sq]; omega
    obtain ⟨ends,off,hsite⟩ := geometry_bound hstart size.literal blockPos size.block ((Nat.mod_le ..).trans hj) room
    have he : entry ≤ B^2+(2*B^2+B) := by
      dsimp only [entry,site]
      rw [sq]
      simpa only [sq] using Nat.add_le_add (Nat.mul_le_mul ht size.sites) hsite
    have hd := size.offsets.2 entry he
    have hl := size.bases.2
    refine ⟨ends,by change lb+entry*2+1 < 2^w; omega,?_⟩
    exact (Nat.add_le_add hd (Nat.sub_le ..)).trans_lt off

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSiteStrings
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open VPVNP.BurstRAM BorderVNP.RoutingISA

private theorem tail_field_bounds (d : Layout) (pp : ℕ → ℕ × ℕ) (j k e : ℕ)
    (he : e < (d.privateRow pp j k).width) :
    d.literal - d.literal/2 ≤ (d.privateRow pp j k).offset+e ∧
      (d.privateRow pp j k).offset+e < d.literal := by
  let t := d.literal/2
  let pos := j*d.description
  let p := slice pos d.description t k
  let u := pos/t+k
  change e < p.2 at he
  have h := (mem_slice_iff pos d.description t k (p.1+e)).mp (show p.1 ≤ p.1+e ∧ p.1+e < p.1+p.2 from ⟨by omega,by omega⟩)
  change pos ≤ p.1+e ∧ _ ∧ u*t ≤ p.1+e ∧ p.1+e < u*t+t at h
  have hl : u*t ≤ p.1 := by simp [p,u,slice]
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ _ < _
  change d.literal-t ≤ (d.literal-t+(p.1-u*t))+e ∧ (d.literal-t+(p.1-u*t))+e < d.literal
  have ht : t ≤ d.literal := Nat.div_le_self _ _
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSourceRegion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA

private theorem live_offset (d : Layout) (lp : ℕ → ℕ × ℕ) (t p f k e : ℕ)
    (he : e < (d.liveRow lp t p f k).width) : (d.liveRow lp t p f k).offset + e < d.literal := by
  let a := p*d.stride+f*(d.literal+(d.teams-1)*d.link)
  let s := slice a d.literal d.block k
  change e < s.2 at he
  obtain ⟨_,hi,_,_⟩ := (mem_slice_iff a d.literal d.block k (s.1+e)).mp
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left he _⟩
  change s.1+e < a+d.literal at hi
  change s.1-a+e < d.literal
  have h : a ≤ s.1 := le_max_left ..
  omega

/-- Compaction can remove empty slices, but every represented bit refers to a true
processor and to a fitted lane of its source field. -/
theorem Layout.populated_source_bounds (d : Layout) (pp lp : ℕ → ℕ × ℕ) {r : Row}
    (hr : r ∈ d.directory pp lp) (hp : 0 < d.processors) {e : ℕ} (he : e < r.width) :
    r.processor < d.processors ∧ r.offset+e < d.literal := by
  obtain ⟨i,_,rfl,_⟩ := (d.mem_directory_iff pp lp r).mp hr
  by_cases part : i < 2*d.entries <;> simp only [row,part,ite_true,ite_false] at he ⊢
  · exact ⟨Nat.mod_lt _ hp,(tail_field_bounds d pp _ _ _ he).2⟩
  · exact ⟨Nat.mod_lt _ hp,live_offset d lp _ _ _ _ _ he⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeMeanPhysicalTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

omit [Fintype Cell] [DecidableEq Cell] [Fintype A] in
/-- The row and column conditions on the actual input that suffice for transporting the
physical load calculation. Zero-width rows may name any valid dummy endpoints. -/
theorem placement_of_columns (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount)
    (hc : ∀ e, let t := cableAt l m (edgeOrd e)
      (t.src = (cells (crossSrc N cell e)).val ∧ t.dst = (cells (crossDst N cell e)).val ∧ t.width = crossWidth N cell e) ∨
      (liveWidth t = 0 ∧ crossWidth N cell e = 0))
    (ha : ∀ a, let t := deliveryAt l m (dataOrd a)
      (t.1 = (cells (recv a)).val ∧ t.2 = dataWidth a) ∨ (t.2 = 0 ∧ dataWidth a = 0))
    (ec : ∀ i ∉ Set.range edgeOrd, liveWidth (cableAt l m i) = 0)
    (dc : ∀ i ∉ Set.range dataOrd, (deliveryAt l m i).2 = 0) :
    RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) := by
  constructor
  · rintro (e|a)
    · let t := cableAt l m (edgeOrd e)
      rcases hc e with ⟨hs,hd,hw⟩ | hz
      · left
        have hdiff : t.src ≠ t.dst := by
          intro h
          exact e.property (cells.injective (Fin.ext (hs.symm.trans (h.trans hd))))
        change Traffic.cable ⟨t.src,_⟩ ⟨t.dst,_⟩ (liveWidth t) =
          Traffic.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)
        rw [liveWidth,ite_eq_right hdiff,hw]
        exact congrArg₂ (fun a b => Traffic.cable a b (crossWidth N cell e)) (Fin.ext hs) (Fin.ext hd)
      · exact Or.inr hz
    · rcases ha a with ⟨hr,hw⟩ | hz
      · left
        change Traffic.delivery ⟨(deliveryAt l m (dataOrd a)).1,_⟩ (deliveryAt l m (dataOrd a)).2 =
          Traffic.delivery (cells (recv a)) (dataWidth a)
        exact congrArg₂ Traffic.delivery (Fin.ext hr) hw
      · exact Or.inr hz
  · rintro (i|j) h
    · exact ec i (fun ⟨e,he⟩ => h ⟨.inl e,congrArg Sum.inl he⟩)
    · exact dc j (fun ⟨a,ha⟩ => h ⟨.inr a,congrArg Sum.inr ha⟩)

end Cube.Physical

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

private theorem limitedSizes (d : Layout) (pb lb extent : ℕ) (pp lp : ℕ → ℕ × ℕ)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent) :
    Sizes d pb lb (limited pp d.entries) (limited lp (d.teams*d.sites)) (placementBound d pb lb extent) := by
  unfold placementBound
  constructor
  case offsets =>
    constructor
    · intro j _
      by_cases h : j<d.entries
      · simp only [limited,h,ite_true]
        have := privateRoom j h
        omega
      · simp [limited,h]
    · intro a _
      by_cases h : a<d.teams*d.sites
      · simp only [limited,h,ite_true]
        have := liveRoom a h
        omega
      · simp [limited,h]
  all_goals omega

private theorem fieldStart_le (d : Layout) (bounds : d.DestinationBounds) (p f : ℕ)
    (hp : p < d.processors) (hf : f < d.fields) :
    p*d.stride + f*(d.literal+(d.teams-1)*d.link) ≤ d.sites*d.block := by
  have last : f*(d.literal+(d.teams-1)*d.link) ≤ d.stride := by
    have cases : f=0 ∨ (f=1 ∧ d.fields=2) := by have := bounds.fields; omega
    rcases cases with h|⟨h,hf⟩
    · simp [h]
    · simp [h,hf,Layout.stride,Nat.two_mul]
  have limit := Nat.mul_le_mul_right d.stride hp
  rw [Nat.succ_mul] at limit
  exact ((Nat.add_le_add_left last _).trans limit).trans bounds.room

private theorem fieldTeam_lt (d : Layout) {i : ℕ} (hi : i < d.candidates) (live : 2*d.entries ≤ i)
    (hp : 0 < d.processors) (hf : 0 < d.fields) :
    ((i-2*d.entries)/(d.literal/d.block+2)/d.fields)/d.processors < d.teams := by
  have step : 0 < d.literal/d.block+2 := Nat.zero_lt_succ _
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  apply (Nat.div_lt_iff_lt_mul hf).mpr
  apply (Nat.div_lt_iff_lt_mul step).mpr
  change i < 2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2) at hi
  omega

/-- The complete candidate loop is safe in actual word memory. The hypotheses on fetched
offsets apply to just the occupied placement table entries, even for the final empty slices. -/
theorem occupied_candidates_fit {d : Layout} {w pb lb extent : ℕ} (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (fields : 0 < d.fields)
    (privateRoom : ∀ j < d.entries, (pp j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (lp a).2 ≤ extent)
    (word : ∀ a, (lp a).2 < 2^w) (room : wordBound (placementBound d pb lb extent) < 2^w)
    (i : ℕ) (hi : i < d.candidates) :
    if i < 2*d.entries then LayoutFitsPrivate d w pb pp i else LayoutFitsLive d w lb lp i := by
  have clipped := candidates_fit (limitedSizes d pb lb extent pp lp privateRoom liveRoom)
    bounds.tail bounds.block room i hi
  by_cases priv : i < 2*d.entries
  · have hj : i/2 < d.entries := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
    simpa only [priv,ite_true,LayoutFitsPrivate,limited,hj] using clipped
  · simp only [priv,ite_false,LayoutFitsLive] at clipped ⊢
    let j := i-2*d.entries
    let pieces := d.literal/d.block+2
    let u := j/pieces
    let a := u/d.fields
    let team := a/d.processors
    let start := (a%d.processors)*d.stride+(u%d.fields)*(d.literal+(d.teams-1)*d.link)
    let site := start/d.block+j%pieces
    let entry := team*d.sites+site
    change EndpointsFit w start d.literal d.block (j%pieces) ∧ lb+entry*2+1 < 2^w ∧
      (limited lp (d.teams*d.sites) entry).2+(max start (site*d.block)-site*d.block) < 2^w at clipped
    refine ⟨clipped.1,clipped.2.1,?_⟩
    change (lp entry).2+(max start (site*d.block)-site*d.block) < 2^w
    by_cases inside : entry < d.teams*d.sites
    · simpa only [limited,inside,ite_true] using clipped.2.2
    · have ht : team < d.teams := fieldTeam_lt d hi (by omega) bounds.processors fields
      have hs : d.sites ≤ site := by
        have h := Nat.mul_le_mul_right d.sites ht
        rw [Nat.succ_mul] at h
        dsimp only [entry] at inside
        omega
      have startRoom : start ≤ site*d.block :=
        (fieldStart_le d bounds _ _ (Nat.mod_lt _ bounds.processors) (Nat.mod_lt _ fields)).trans
          (Nat.mul_le_mul_right _ hs)
      simpa only [max_eq_right startRoom,Nat.sub_self,Nat.add_zero] using word entry

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryOccupiedRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM

/-- Publish the compact seven-word directory starting from the actual native frame and
occupied placements. Word fit is needed only for meaningful entries. The unused terminal
live slices can read any word at all. -/
theorem occupied_program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d : Layout) (base pb lb extent : ℕ) (bound : d.DestinationBounds)
    (teams : 0 < d.teams) (fields : 0 < d.fields) (sites : d.processors ≤ d.sites)
    (originals : d.entries ≤ d.teams*d.sites)
    (shape : frameLayout (readings pub) (readings m) = d)
    (starts : frameField (readings pub) (readings m) 8 = base ∧
      frameField (readings pub) (readings m) 64 = pb ∧ frameField (readings pub) (readings m) 65 = lb)
    (privateRoom : ∀ j < d.entries, (placement (readings m) pb j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (placement (readings m) lb a).2 ≤ extent)
    (room : wordBound (placementBound d pb lb extent) < 2^w)
    (before : (pub 0).val+70 < base) (arrays : base+7*d.candidates ≤ pb ∧ base+7*d.candidates ≤ lb) :
    let pp := placement (readings m) pb
    let lp := placement (readings m) lb
    let rows := d.directory pp lp
    ∃ es t, Runs pub mac program s m es t (publish m (pub 0).val base rows) ∧
      traceCost es ≤ setup.slots+(candidate.slots+19)*(8*(d.teams*d.sites))+8 := by
  intro pp lp rows
  let B := placementBound d pb lb extent
  have ss := limitedSizes d pb lb extent pp lp privateRoom liveRoom
  have scale : B ≤ wordBound B := by unfold wordBound; nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have fits := occupied_candidates_fit pp lp bound fields privateRoom liveRoom
    (fun a => (m (lb+a*2+1)).isLt) room
  have begin := program_runs pub mac s m
  dsimp only at begin
  rw [shape,starts.1,starts.2.1,starts.2.2] at begin
  have slots : d.processors*d.literal ≤ d.sites*d.block :=
    (Nat.mul_le_mul_left _ (by
      change d.literal ≤ d.fields*d.literal+(d.teams-1)*d.link
      exact (Nat.le_mul_of_pos_left _ fields).trans (Nat.le_add_right ..))).trans bound.room
  obtain ⟨es,t,run,ticks⟩ := begin teams bound.processors bound.block before (ss.stride.trans_lt (scale.trans_lt room))
    (arrays.1.trans_lt (ss.bases.1.trans_lt (scale.trans_lt room))) arrays.1 arrays.2 fits
  have nc := d.candidates_le bound.block bound.fields slots sites originals
  exact ⟨es,t,run,ticks.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ nc) _) _)⟩

end Packing.Directory.ISA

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

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      OAI.Computability.BorderVNP.ParseRecords.eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDataColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM Packing.Directory
open DiagonalResidueRAM (word word_val)
open Packing.Directory.ISA (encodeRows encodeRows_length)

variable {w : ℕ}

private theorem row_words (r : Row) : r.words.length = 7 := rfl

private theorem encodeRows_at (rows : List Row) (i : Fin rows.length) (j : Fin 7) :
    (encodeRows w rows)[i.val*7+j.val]? = some (word w ((rows[i.val]).words[j.val]'j.isLt)) := by
  induction rows with
  | nil => exact i.elim0
  | cons r rows ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,encodeRows,List.flatMap_cons,List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem?_eq_getElem (by simpa only [List.length_map,row_words] using j.isLt),
        List.getElem_map]
    · change (r.words.map (word w) ++ encodeRows w rows)[(k.val+1)*7+j.val]? = some _
      have atEnd : (r.words.map (word w)).length ≤ (k.val+1)*7+j.val := by rw [List.length_map,row_words]; omega
      rw [List.getElem?_append_right atEnd,List.length_map,row_words,
        show (k.val+1)*7+j.val-7 = k.val*7+j.val by omega]
      exact ih k

/-- A read from the true input published by the placement generator recovers the
seven original natural fields, at their true compacted row number. -/
theorem DataWriter.demandAt_published (m : Memory w) (frame base : ℕ) (rows : List Row)
    (before : frame+9 < base) (i : Fin rows.length)
    (fitted : ∀ x ∈ rows[i.val].words, x < 2^w) :
    demandAt (readings (Packing.Directory.ISA.publish m frame base rows)) (base+i.val*7) = rows[i.val] := by
  obtain ⟨_,read⟩ := Packing.Directory.ISA.publish_read m frame base rows before
  have atWord (j : Fin 7) : readings (Packing.Directory.ISA.publish m frame base rows)
      (base+i.val*7+j.val) = (rows[i.val]).words[j.val]'j.isLt := by
    have room : i.val*7+j.val < (encodeRows w rows).length := by rw [encodeRows_length]; have := i.isLt; have := j.isLt; omega
    have eq := encodeRows_at (w := w) rows i j
    rw [List.getElem?_eq_getElem room] at eq
    have h := read ⟨i.val*7+j.val,room⟩
    change (Packing.Directory.ISA.publish m frame base rows (base+i.val*7+j.val)).val = _
    rw [Nat.add_assoc, h]
    change ((encodeRows w rows)[i.val*7+j.val]'room).val = _
    exact (congrArg Fin.val (Option.some.inj eq)).trans (word_val _ _ (fitted _ (List.getElem_mem j.isLt)))
  exact congrArg₇_row (atWord 0) (atWord 1) (atWord 2) (atWord 3) (atWord 4) (atWord 5) (atWord 6)
where
  congrArg₇_row {a b c d e f g a' b' c' d' e' f' g' : ℕ}
      (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') (he : e = e') (hf : f = f') (hg : g = g') :
      Row.mk a b c d e f g = Row.mk a' b' c' d' e' f' g' := by subst_vars; rfl

end RoutingISA.Transmission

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

/-- All three words for an occupied sparse slot on the actual network. -/
theorem row_edge (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.Edge) :
    row F x (edgeID e) = if cell (N.src e) = cell (N.dst e) ∨ N.width e = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e)).val,(cell (N.dst e)).val,N.width e⟩ := by
  have he : (data F x).edge (edgeID e) = N.width e := h.edge e
  simp only [row,OAI.Computability.BorderVNP.Packing.CellAddressPhysical.srcKey N cell aux siteID edgeID portID F h,OAI.Computability.BorderVNP.Packing.CellAddressPhysical.dstKey N cell aux siteID edgeID portID F h,
    he,code,Fin.val_inj]

/-- A positive-width crossing row supplies the true endpoints and compressed width. -/
theorem row_crossing (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.CrossingEdge cell) :
    row F x (wireOrd N cell edgeID e) = if N.width e.val = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e.val)).val,(cell (N.dst e.val)).val,N.width e.val⟩ := by
  simpa only [wireOrd,Embedding.trans_apply,Embedding.subtype_apply,e.property,false_or] using
    row_edge N cell aux siteID edgeID portID F h code e.val

/-- Vacant slots have zero width irrespective of the unresolved site pointer. -/
theorem row_hole (h : Represents N cell aux siteID edgeID portID F x)
    (i : Fin m) (hi : i ∉ Set.range edgeID) : row F x i = ⟨0,0,0⟩ := by
  exact ite_eq_left (Or.inr (h.edgeHole i hi))

/-- Every slot outside the crossing-edge embedding has three zero words. -/
theorem row_unused (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (i : Fin m) (hi : i ∉ Set.range (wireOrd N cell edgeID)) :
    row F x i = ⟨0,0,0⟩ := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    have same : cell (N.src e) = cell (N.dst e) := by
      by_contra ne
      exact hi ⟨⟨e,ne⟩,rfl⟩
    rw [row_edge N cell aux siteID edgeID portID F h code,ite_eq_left (Or.inl same)]
  · exact row_hole N cell aux siteID edgeID portID F h i occupied

/-- Every sparse cable row names legal cells, including the zero sentinel. -/
theorem row_endpoints (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (pos : 0 < C) (i : Fin m) :
    (row F x i).src < C ∧ (row F x i).dst < C := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    rw [row_edge N cell aux siteID edgeID portID F h code]
    split
    · exact ⟨pos,pos⟩
    · exact ⟨(cell _).isLt,(cell _).isLt⟩
  · rw [row_hole N cell aux siteID edgeID portID F h i occupied]
    exact ⟨pos,pos⟩

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeLabelProducerVolumes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex
open scoped BigOperators Classical

end Packing.CableTriples

namespace Packing.Directory

open scoped BigOperators

/-- Every nonempty candidate is sourced at an actual team. In the private region
this follows from intersection with the allocated concatenation of processor tails. -/
theorem Layout.populated_team (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (hp : 0 < d.processors) (hf : 0 < d.fields)
    (fits : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {r : Row} (mem : r ∈ d.directory pp lp) : r.team < d.teams := by
  obtain ⟨i,hi,rfl,positive⟩ := (d.mem_directory_iff pp lp r).mp mem
  by_cases priv : i < 2*d.entries
  · simp only [Layout.row,ite_eq_left priv] at positive ⊢
    let j := i/2
    let tail := d.literal/2
    let start := j*d.description
    let k := i%2
    let p := slice start d.description tail k
    change 0 < p.2 at positive
    have hit := (mem_slice_iff start d.description tail k p.1).mp
      ⟨le_rfl,Nat.lt_add_of_pos_right positive⟩
    change _ ∧ p.1 < start+d.description ∧ _ ≤ p.1 ∧ _ at hit
    have a : j < d.entries := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
    have h := (Nat.mul_le_mul_right d.description a).trans fits
    have upto : start+d.description ≤ d.teams*d.processors*tail := by
      simpa only [start,tail,Nat.succ_mul] using h
    have mul : (start/tail+k)*tail < (d.teams*d.processors)*tail := hit.2.2.1.trans_lt (hit.2.1.trans_le upto)
    exact (Nat.div_lt_iff_lt_mul hp).mpr (Nat.lt_of_mul_lt_mul_right mul)
  · simp only [Layout.row,ite_eq_right priv,Layout.liveRow]
    let pieces := d.literal/d.block+2
    have pos : 0 < pieces := Nat.zero_lt_succ _
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    apply (Nat.div_lt_iff_lt_mul hf).mpr
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold candidates at hi
    dsimp [pieces]
    omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedDirectoryRowFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The fitted ends of the source arrays and the occupied receiving intervals
bound every word actually emitted in the compact directory. -/
theorem Layout.populated_words_fit_of_slabs (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) («fields» : 0 < d.fields)
    (tails : d.entries*d.description ≤ d.teams*d.processors*(d.literal/2))
    {W : ℕ} (teamsFit : d.teams ≤ 2^W) (procFit : d.processors ≤ 2^W)
    (fieldFit : d.fields ≤ 2^W) (literalFit : d.literal < 2^W)
    (cellFit : ∀ key, (d.keyPlacement pp lp key).1 < 2^W)
    (endFit : ∀ key, (d.keyPlacement pp lp key).2 + d.keyWidth key ≤ 2^W)
    (i : Fin (d.directory pp lp).length) :
    ∀ a ∈ (d.directory pp lp)[i.val].words, a < 2^W := by
  let r := (d.directory pp lp)[i.val]
  have mem : r ∈ d.directory pp lp := List.getElem_mem i.isLt
  obtain ⟨j,hj,row,pos⟩ := (d.mem_directory_iff pp lp r).mp mem
  have team := (d.populated_team pp lp bounds.processors «fields» tails mem).trans_le teamsFit
  have ⟨proc,last⟩ := d.populated_source_bounds pp lp mem bounds.processors
    (e := r.width-1) (by omega)
  have procWord := proc.trans_le procFit
  have field : r.field < d.fields := by
    rw [← row]
    by_cases p : j < 2*d.entries
    · simpa only [Layout.row,p,ite_true,Layout.privateRow] using «fields»
    · simp only [Layout.row,p,ite_false,Layout.liveRow]
      exact Nat.mod_lt _ «fields»
  have fieldWord := field.trans_le fieldFit
  let b : d.CandidateBit pp lp := ⟨⟨j,hj⟩,⟨0,by change 0 < (d.row pp lp j).width; rwa [row]⟩⟩
  let x := d.destinationKey pp lp bounds b
  obtain ⟨hc,hs⟩ := d.destinationKey_placement pp lp bounds b
  change (d.row pp lp j).cell = (d.keyPlacement pp lp x.1).1 at hc
  change (d.row pp lp j).slot + 0 = (d.keyPlacement pp lp x.1).2 + x.2.val at hs
  rw [row] at hc hs
  have cellWord := hc ▸ cellFit x.1
  have slotWord := (Nat.add_lt_add_left x.2.isLt (d.keyPlacement pp lp x.1).2).trans_le (endFit x.1)
  change ∀ a ∈ r.words, a < 2^W
  intro a ha
  simp only [Row.words,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h <;> omega

end Packing.Directory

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

/-- Existing core, tally, cube and placement-frame operands retain their selected
values when the geometry fields are filled. -/
theorem fields_other (old : Fin 81 → Word w) (fresh u k o b off ell : ℕ) (j : Fin 81)
    (other : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
    fields old fresh u k o b off ell j = old j := by
  unfold fields
  split <;> simp_all

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeSiteMacro
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open VPVNP.BurstRAM CellMacro.Generator CellDispatch TeamPrivateTape

/-- The genuine library read by the signed processor coincides at every instruction
slot with the installed compact macro evaluator. -/
theorem siteLibrary_installed {w : ℕ} (gen : Fragment IO) (n : ℕ) :
    TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n) =
      install gen n (TeamSiteEvents.macros (siteLibrary gen) (nativeClock n)) := by
  funext i
  by_cases h : i = 0
  · subst i
    rw [install,Function.update_self]
    rfl
  · rw [install,Function.update_of_ne h]

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableColumns
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Cube.LabelIndex CellAddressCircuit ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

variable {s m n C d k w b W : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Decoding the native geometry outputs yields the same triple as the endpoint lookup. -/
theorem cableAt_outputs (hk : k ≤ b) (hw : w ≤ b) (outFit : b ≤ W) (x : σ → Bool)
    (l : Cube.LabelIndex.Layout) (mz : Memory W)
    (outputs : ∀ a : Fin (m*3), mz (l.cables+a.val) = word W (value fun j => (frame F hk hw).eval x (a,j)))
    (i : Fin m) : cableAt l (readings mz) i = row F x i := by
  have col (c : Fin 3) : readings mz (l.cables+i.val*3+c.val) = get (row F x i) c := by
    have raw := outputs (index i c)
    rw [index_val,frame_value] at raw
    have hfit := (value_lt (fun j => (frame F hk hw).eval x (index i c,j))).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) outFit)
    rw [frame_value] at hfit
    change (mz (l.cables+i.val*3+c.val)).val = _
    rw [← Nat.add_assoc] at raw
    exact (congrArg Fin.val raw).trans (word_val _ _ hfit)
  have a := col 0
  have b := col 1
  have c := col 2
  cases r : row F x i with
  | mk v u t =>
    rw [r] at a b c
    change Cube.LabelIndex.Cable.mk _ _ _ = _
    congr 1

/-- The complete geometry output is unchanged at an address outside the compact data writes. -/
theorem published_outside (mz : Memory W) (head base : ℕ) (rows : List Directory.Row)
    (a : ℕ) (different : a ≠ head+9) (outside : a < base ∨ base+7*rows.length ≤ a) :
    Directory.ISA.publish mz head base rows a = mz a := by
  rw [Directory.ISA.publish,Function.update_of_ne different,Directory.ISA.putWords_outside]
  simpa only [Directory.ISA.encodeRows_length] using outside

/-- Cable columns are immutable during publication of the separate delivery directory. -/
theorem cableAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (header : head+9 < l.cables)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*rows.length ≤ l.cables)
    (i : Fin l.cableCount) :
    cableAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i = cableAt l (readings mz) i := by
  have col (j : Fin 3) : Directory.ISA.publish mz head l.deliveries rows (l.cables+i.val*3+j.val) =
      mz (l.cables+i.val*3+j.val) := by
    have := i.isLt
    have := j.isLt
    exact published_outside mz head l.deliveries rows _ (by omega) (by omega)
  change Cube.LabelIndex.Cable.mk _ _ _ = Cube.LabelIndex.Cable.mk _ _ _
  have hs := congrArg Fin.val (col 0)
  have hd := congrArg Fin.val (col 1)
  have hw := congrArg Fin.val (col 2)
  congr 1

/-- The chooser reads exactly the receiving cell and width of each nonempty delivery. -/
theorem deliveryAt_publish (mz : Memory W) (head : ℕ) (l : Cube.LabelIndex.Layout) (rows : List Directory.Row)
    (before : head+9 < l.deliveries) (i : Fin rows.length) (fits : ∀ a ∈ rows[i.val].words, a < 2^W) :
    deliveryAt l (readings (Directory.ISA.publish mz head l.deliveries rows)) i =
      (rows[i.val].cell,rows[i.val].width) :=
  congrArg (fun r : Directory.Row => (r.cell,r.width)) (Transmission.DataWriter.demandAt_published mz head l.deliveries rows before i fits)

/-- For a nonempty data row, its destination lies in the finite cell table because
a real lane recovers a private description or an original team/site key. -/
theorem delivery_cell_lt (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : D.DestinationBounds)
    (legal : ∀ key, (D.keyPlacement pp lp key).1 < C) (i : Fin (D.directory pp lp).length) :
    (D.directory pp lp)[i.val].cell < C := by
  have pos : 0 < (D.directory pp lp)[i.val].width := ((D.mem_directory_iff pp lp _).mp
    (List.getElem_mem i.isLt)).choose_spec.2.2
  let bit : D.PopulatedBit pp lp := ⟨i,⟨0,pos⟩⟩
  let raw := D.rawBit pp lp bit
  have eq := (D.destinationKey_placement pp lp bound raw).1
  have actual := congrArg Directory.Row.cell (D.populatedRow pp lp i)
  exact (actual.trans eq) ▸ legal _

end Packing.CableTriples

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

/-- Inputs of the other native stages can be selected independently. -/
theorem extension_other {W : ℕ} (other : Fin 81 → Word W) (origin m C J : ℕ) (i : Fin 81)
    (outside : i.val+31 ∉ [64,65,87]) : extension other origin m C J i = other i := by
  unfold extension
  split <;> simp_all

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCableMeans
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing BorderVNP.Cube Cube.Physical Cube.LabelIndex CellAddressCircuit CellAddressPhysical
open ParseBatchSort RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Function

variable {D s n d k w b W : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (l : LabelIndex.Layout) (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s l.cableCount n l.cells d k w σ) {x : σ → Bool}

/-- For the real geometry and compact directory outputs, the native sparse arrays
supply legal endpoints and the exact row placement for the physical chooser. -/
theorem published_placement (hk : k ≤ b) (hw : w ≤ b) (wordFit : b ≤ W)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (cells : 0 < l.cells) (mz : Memory W) (head : ℕ)
    (geom : ∀ i : Fin (l.cableCount*3), mz (l.cables+i.val) = word W (value fun j => (frame F hk hw).eval x (i,j)))
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (bound : dir.DestinationBounds)
    (legal : ∀ key, (dir.keyPlacement pp lp key).1 < l.cells) (count : (dir.directory pp lp).length = l.deliveryCount)
    (header : head+9 < l.cables) (before : head+9 < l.deliveries)
    (separate : l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables)
    (fits : ∀ i : Fin (dir.directory pp lp).length, ∀ a ∈ (dir.directory pp lp)[i.val].words, a < 2^W) :
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    let recv (i : Fin rows.length) := (⟨rows[i.val].cell,delivery_cell_lt dir pp lp bound legal i⟩ : Fin l.cells)
    let size (i : Fin rows.length) := rows[i.val].width
    ∃ ep : Endpoints l mem,
      MeanChoice.RowPlacement (networkRows N cell recv size) (fromTables l mem ep) (Equiv.refl _)
        ((wireOrd N cell edgeID).sumMap (finCongr count).toEmbedding) := by
  intro rows mem recv size
  have hc (i : Fin l.cableCount) : cableAt l mem i = row F x i :=
    (cableAt_publish mz head l rows header (by simpa only [rows,count] using separate) i).trans
      (cableAt_outputs F hk hw wordFit x l mz geom i)
  have hd (i : Fin rows.length) : deliveryAt l mem i = (rows[i.val].cell,rows[i.val].width) :=
    deliveryAt_publish mz head l rows before i (fits i)
  have ep : Endpoints l mem := by
    constructor
    · intro i hi
      rw [hc ⟨i,hi⟩]
      exact row_endpoints N cell aux siteID edgeID portID F net code cells _
    · intro i hi
      let j : Fin rows.length := ⟨i,by simpa only [rows,count] using hi⟩
      rw [hd j]
      exact delivery_cell_lt dir pp lp bound legal j
  refine ⟨ep,placement_of_columns N cell recv size l mem ep (Equiv.refl _) (wireOrd N cell edgeID)
    (finCongr count).toEmbedding ?_ ?_ ?_ ?_⟩
  · intro e
    dsimp only
    rw [hc,row_crossing N cell aux siteID edgeID portID F net code]
    split
    · exact Or.inr ⟨rfl,by assumption⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
  · intro i
    exact Or.inl ⟨congrArg Prod.fst (hd i),congrArg Prod.snd (hd i)⟩
  · intro i hi
    rw [hc,row_unused N cell aux siteID edgeID portID F net code i hi]
    rfl
  · intro i hi
    exact (hi ((finCongr count).surjective i)).elim

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryPreparedInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader

/-- The ordinary boot and broadcast-copy postcondition supplies exactly these inputs. -/
theorem ProfileOperands.from_boot {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L} {f A rp pub bits bank mem}
    (h : BootHeaderState (w := w) (d := d) P f A rp pub bits bank mem) : ProfileOperands P f A rp pub bits mem :=
  ⟨h.input,h.frame,h.extension,h.header⟩

/-- Every possible true pin assignment produces the same profile, advice and geometry
operands on the real post-preparation memory. -/
theorem ProfileOperands.prepared {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f A} {rp : ReferencePacket w d} {pub bits mem} (h : ProfileOperands P f A rp pub bits mem)
    (guess : ℕ → Bool) (input : PinClear L 0 P.header.length) (frame : PinClear L (pub 0).val 112)
    (header : PinClear L f.dst bits.length) : ProfileOperands P f A rp pub bits (Pins.preparedMemory L guess mem L.count) := by
  refine ⟨fun a ha => ?_,h.frame.congr (fun i hi => ?_),fun i => ?_,fun i => ?_⟩
  · have eq := input.read guess mem a ha
    rw [Nat.zero_add] at eq
    exact eq.trans (h.input a ha)
  · exact congrArg Fin.val (frame.read guess mem i (by omega))
  · simpa only [Nat.add_assoc] using (frame.read guess mem (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using h.extension i)
  · exact (header.read guess mem i i.isLt).trans (h.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingPlaced
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA

open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

/-- Its six public operands and indirect tail capacity are the installed frame fields. -/
theorem privateFields {head origin m C J desc gap : ℕ} {mem : ℕ → ℕ} (h : Header head origin m C J mem)
    (entries : mem (head+66) = J) (width : mem (head+69) = desc) (tail : mem (mem (head+92)+8) = gap) :
    (privateLayout head origin m C J desc gap).Fields mem :=
  ⟨⟨h.privatePairs,entries,width⟩,⟨h.ends,h.cells,h.edges⟩,tail⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingPrefix
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P)

private theorem prefix_le (owners : ℕ → ℕ) (desc i c : ℕ) : PrivatePlacement.prefixCounts owners desc i c ≤ i*desc := by
  unfold PrivatePlacement.prefixCounts
  calc
    _ ≤ ∑ _j ∈ Finset.range i, desc := Finset.sum_le_sum fun j _ => by split <;> omega
    _ = i*desc := by simp

include net code fit

/-- Numerical address room and the real emitted owners/counts imply every bounded-word
premise of the native placement loop. -/
theorem Image.privateFit {W : ℕ} (head origin desc gap : ℕ) (before : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (headRoom : head+92 < 2^W) (control : before (head+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    (privateLayout head origin m C J desc gap).Fits W before := by
  let b := bases origin m C J
  let l := privateLayout head origin m C J desc gap
  have h := img.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owner (i : Fin J) : l.owner before i = (cell (original i)).val := by
    simpa only [l,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val] using
      congrArg Prod.fst (h.1 i)
  constructor
  case frame => exact headRoom
  case control => exact control
  case owners => intro i hi; rw [owner ⟨i,hi⟩]; exact Fin.isLt _
  case values =>
    intro i hi
    let p : Fin J := ⟨i,hi⟩
    let c := cell (original p)
    have a := owner p
    have total := h.2.1 c
    have initial : l.supplied = b.supplied := by dsimp [l,b,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have charge := bankRoom c
    have one := prefix_le (l.owner before) desc i c.val
    have bound := Nat.mul_le_mul_right desc (show i+1 ≤ J from hi)
    rw [Nat.add_mul,Nat.one_mul] at bound
    change before (l.supplied+l.owner before i)+gap+PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i) < 2^W ∧
      PrivatePlacement.prefixCounts (l.owner before) desc i (l.owner before i)+desc < 2^W
    change l.owner before i = c.val at a
    rw [a,initial,total]
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at *
  all_goals omega

/-- Start at the real reconstructed word memory. The fixed prefix program returns
the true per-cell description placement with its linear tick charge. -/
theorem Image.private_run {W : ℕ} (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8)
    (s₀ : Bank W) (mz : Memory W) (origin desc gap : ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mz))
    (header : Header (pub 0).val origin m C J (readings mz))
    (entries : readings mz ((pub 0).val+66) = J) (descField : readings mz ((pub 0).val+69) = desc)
    (gapField : readings mz (readings mz ((pub 0).val+92)+8) = gap)
    (headRoom : (pub 0).val+92 < 2^W) (control : readings mz ((pub 0).val+92)+8 < 2^W)
    (arrayRoom : (bases origin m C J).livePairs < 2^W)
    (bankRoom : ∀ c, suppliedSize N cell c+gap+J*desc < 2^W) :
    let l := privateLayout (pub 0).val origin m C J desc gap
    BoundedRun pub mac PrivatePlacement.program s₀ mz (PrivatePlacement.setup.slots+(J*15+1))
      (fun z => l.Image (readings mz) J z.mem) := by
  intro l
  apply PrivatePlacement.run_program pub mac l s₀ mz
    (img.privateFit N cell aux siteID edgeID portID F net code fit original live (pub 0).val origin desc gap
      (readings mz) headRoom control arrayRoom bankRoom) rfl (privateFields header entries descField gapField)
  intro c hc
  simpa only [l,privateLayout,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using
    img.counterAt ⟨c,hc⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingTraffic
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.LabelIndex Cube.Physical DiagonalResidueRAM ParseBatchSort
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- Every cable word emitted by geometry survives the native private prefix pass. -/
theorem Image.cable_after_private {W : ℕ} (hk : k ≤ w) (wFit : w ≤ W) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (head origin desc gap : ℕ) (before : ℕ → ℕ) (mz : Memory W)
    (h : Image F old ports x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings mz))
    (a : Fin (m*3)) : mz (origin+a.val) = word W (value fun j => (CableTriples.frame F hk le_rfl).eval x (a,j)) := by
  let u := finProdFinEquiv.symm a
  have ord : CableTriples.index u.1 u.2 = a := finProdFinEquiv.apply_symm_apply a
  have addr : a.val = u.1.val*3+u.2.val := (congrArg Fin.val ord).symm.trans (CableTriples.index_val ..)
  have preserve : readings mz (origin+a.val) = before (origin+a.val) := by
    apply run.outside
    · intro i hi
      dsimp [privateLayout,bases]
      have := a.isLt
      omega
    · left
      dsimp [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
      have := a.isLt
      omega
  apply Fin.ext
  rw [word_val _ _ ((value_lt _).trans_le (Nat.pow_le_pow_right (by decide : 0<2) wFit))]
  calc
    _ = before (origin+a.val) := preserve
    _ = CableTriples.get (CableTriples.row F x u.1) u.2 := by simpa only [addr,Nat.add_assoc] using h.cable u.1 u.2
    _ = _ := by rw [←ord,CableTriples.frame_value]

/-- The real prefix and demand writers preserve the cable array and produce precisely
the incoming rows at their actual physical cells. -/
theorem after_private_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ k, bits (live k) = dir.block) (bound : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mz : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let pairs := bases l.cables l.cableCount l.cells dir.entries
    let pp := Directory.ISA.placement (readings mz) q.raw
    let lp := Directory.ISA.placement (readings mz) pairs.livePairs
    let rows := dir.directory pp lp
    let mem := readings (Directory.ISA.publish mz head l.deliveries rows)
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mz) → q.Fits W before →
    rows.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin rows.length, ∀ a ∈ rows[i.val].words, a < 2^W) →
    ∃ recv : Fin rows.length → Fin l.cells, (∀ i, (recv i).val = rows[i.val].cell) ∧
      ∃ ep : Endpoints l mem, ∃ dataOrd : Fin rows.length ≃ Fin l.deliveryCount,
        MeanChoice.RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l mem ep)
          (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q pairs pp lp rows mem h run room count headC headD sep rawFit
  let place := h.networkPlacement N cell aux siteID edgeID portID F net code fit dir original live width
    head l.cables gap before (readings mz) run room
  have legal (key : dir.DestinationKey) : (dir.keyPlacement pp lp key).1 < l.cells := by
    have eq := congrArg Prod.fst (place.entry key)
    exact eq ▸ Fin.isLt _
  have cable := h.cable_after_private F hk wFit _ _ head l.cables dir.description gap before mz run
  obtain ⟨ep,chosen⟩ := CableTriples.published_placement N l cell aux siteID edgeID portID F hk le_rfl wFit
    net code cells mz head cable dir pp lp bound legal count headC headD sep rawFit
  exact ⟨_,fun _ => rfl,ep,finCongr count,chosen⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingOccupiedOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1200000 in
/-- All native occupied slot words satisfy the actual cell-bank capacity. No bound
is imposed on values of unrelated RAM words outside these two arrays. -/
theorem Image.occupied_offsets (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P)
    (head origin desc gap extent : ℕ) (before after : ℕ → ℕ)
    (h : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (run : (privateLayout head origin m C J desc gap).Image before J after)
    (cap : ∀ c, suppliedSize N cell c+gap+J*desc ≤ extent) :
    let b := bases origin m C J
    (∀ j < J, (Directory.ISA.placement after b.privatePairs j).2 ≤ extent) ∧
      ∀ a < A, (Directory.ISA.placement after b.livePairs a).2 ≤ extent := by
  intro b
  let q := privateLayout head origin m C J desc gap
  have facts := h.placed N cell aux siteID edgeID portID F net code fit original live origin before
  constructor
  · intro j hj
    let i : Fin J := ⟨j,hj⟩
    let c := cell (original i)
    have owner : q.owner before j = c.val := by
      simpa only [q,privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 j]
        using congrArg Prod.fst (facts.1 i)
    have counts := facts.2.1 c
    have sup : q.supplied = b.supplied := by dsimp [b,q,privateLayout,bases,PrivatePlacement.Layout.supplied]; omega
    have val := run.slots j hj
    change after (q.raw+2*j+1) = before (q.supplied+q.owner before j)+gap+
      PrivatePlacement.prefixCounts (q.owner before) desc j (q.owner before j) at val
    rw [owner,sup,counts] at val
    have earlier := (prefix_le (q.owner before) desc j c.val).trans (Nat.mul_le_mul_right desc hj.le)
    change after (q.raw+j*2+1) ≤ extent
    rw [Nat.mul_comm j 2,val]
    exact (Nat.add_le_add_left earlier _).trans (cap c)
  · intro a ha
    let i : Fin A := ⟨a,ha⟩
    let p := live i
    let c := cell (N.attach p)
    have beforeSlot := congrArg Prod.snd (facts.2.2.2 i)
    have same := run.outside (b.livePairs+a*2+1)
      (fun j hj => by dsimp [b,privateLayout,bases]; omega)
      (Or.inr (by dsimp [b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; omega))
    have bound := CellSlabs.end_le_capacity (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)
      (Sum.inr ⟨p,rfl⟩)
    let port : Supplied N cell c := .inr ⟨p,rfl⟩
    let pos := CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) port
    have bound' : pos + suppliedWidth N cell c port ≤ suppliedSize N cell c := by
      unfold suppliedSize
      convert! bound using 1
      congr 2
      exact Subsingleton.elim _ _
    change after (b.livePairs+a*2+1) ≤ extent
    change before (b.livePairs+a*2+1) = pos at beforeSlot
    rw [same,beforeSlot]
    exact (Nat.le_add_right ..).trans (bound'.trans (by have := cap c; omega))

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingChooserHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open RoutingISA VPVNP.BurstRAM DiagonalResidueRAM Cube.LabelIndex

/-- Frame 6 is the actual geometry result, 7 the full physical cable count, 8 the
demand base, 9 its populated length, and 11 the true cell count after publication. -/
theorem chooser_header {W head origin m C J desc gap base : ℕ} (before : ℕ → ℕ)
    (after : Memory W) (rows : List Directory.Row) (initial : Header head origin m C J before)
    (f8 : before (head+8) = base) (headGeom : head+11 < origin) (headDemand : head+11 < base)
    (run : (privateLayout head origin m C J desc gap).Image before J (readings after))
    (fit : rows.length < 2^W) :
    let mem := readings (Directory.ISA.publish after head base rows)
    let l := Cube.LabelIndex.layout head mem
    l.cables = origin ∧ l.cableCount = m ∧ l.deliveries = base ∧
      l.deliveryCount = rows.length ∧ l.cells = C := by
  intro mem l
  have kept (i : ℕ) (hi : i ≤ 11) (ne : i ≠ 9) : mem (head+i) = before (head+i) := by
    have d := CableTriples.published_outside after head base rows (head+i) (by omega) (Or.inl (by omega))
    have p := private_before_ends run (head+i) (by dsimp [bases]; omega)
    exact (congrArg Fin.val d).trans p
  have cnt := (Directory.ISA.publish_read after head base rows (by omega)).1
  exact ⟨(kept 6 (by decide) (by decide)).trans initial.cables,
    (kept 7 (by decide) (by decide)).trans initial.edges,
    (kept 8 (by decide) (by decide)).trans f8,(congrArg Fin.val cnt).trans (word_val _ _ fit),
    (kept 11 (by decide) (by decide)).trans initial.cells⟩

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedRoutingPublishedRun
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open scoped Classical

variable {D s m n C d k b W : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable {σ : Type*} [Fintype σ]

set_option maxHeartbeats 1000000 in
/-- One real native instruction trace computes the occupied placements and all seven-word
delivery records. Its two portions make no guesses and have positive sign. -/
theorem Image.publish_directory (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin C)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n C d k b σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : Fin (dir.teams*dir.sites) → P)
    (origin base gap extent : ℕ) (pub : Arg → Word W) (mac : TeamOpcode.Macros W 8) (bank : Bank W) (mem : Memory W)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin (readings mem))
    (header : Header (pub 0).val origin m C dir.entries (readings mem))
    (shape : Directory.ISA.frameLayout (readings pub) (readings mem) = dir)
    (dest : frameField (readings pub) (readings mem) 8 = base)
    (readGap : readings mem (readings mem ((pub 0).val+92)+8) = gap)
    (controlRoom : readings mem ((pub 0).val+92)+8 < 2^W)
    (before : (pub 0).val+92 < base) (reserve : base+7*dir.candidates ≤ origin)
    (bounds : dir.DestinationBounds) (teams : 0 < dir.teams) (fields : 0 < dir.fields)
    (sites : dir.processors ≤ dir.sites) (originals : dir.entries ≤ dir.teams*dir.sites)
    (cap : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) :
    let head := (pub 0).val
    let b₀ := bases origin m C dir.entries
    let q := privateLayout head origin m C dir.entries dir.description gap
    Directory.ISA.wordBound (Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent) < 2^W →
    ∃ (es fs : List (TeamRAM.Event W)) (t u : Bank W) (mid : Memory W),
      let rows := dir.directory (Directory.ISA.placement (readings mid) b₀.privatePairs)
        (Directory.ISA.placement (readings mid) b₀.livePairs)
      let result := Directory.ISA.publish mid head base rows
      Runs pub mac PrivatePlacement.program bank mem es t mid ∧ q.Image (readings mem) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program t mid fs u result ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) bank mem (es++fs) u result ∧
      traceCost (es++fs) ≤ PackedHistoryCircuit.deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ∀ ev ∈ es++fs, ev.choices = [] ∧ ev.sign = .plus := by
  intro head b₀ q room
  let B := Directory.ISA.placementBound dir b₀.privatePairs b₀.livePairs extent
  have small : B < 2^W := by
    refine lt_of_le_of_lt ?_ room
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have limits : b₀.livePairs ≤ B ∧ extent ≤ B := by dsimp [B,Directory.ISA.placementBound]; omega
  have lo : origin ≤ b₀.livePairs := by dsimp [b₀,bases]; omega
  have hl : base ≤ origin := (Nat.le_add_right ..).trans reserve
  have headerRoom := before.trans_le (hl.trans (lo.trans limits.1))
  have entries : readings mem (head+66) = dir.entries := congrArg Directory.Layout.entries shape
  have desc : readings mem (head+69) = dir.description := congrArg Directory.Layout.description shape
  obtain ⟨es,t,mid,run,ct,pref⟩ := img.private_run N cell aux siteID edgeID portID F net code fit original live
    pub mac bank mem origin dir.description gap header entries desc readGap (headerRoom.trans small) controlRoom
    (limits.1.trans_lt small) (fun c => (cap c).trans_lt (limits.2.trans_lt small))
  change q.Image (readings mem) dir.entries (readings mid) at pref
  have kept (j : ℕ) (hj : j≤92) : frameField (readings pub) (readings mid) j =
      frameField (readings pub) (readings mem) j := by
    apply private_before_ends pref
    change head+j < (bases origin m C dir.entries).ends
    dsimp only [bases]
    omega
  have now : Directory.ISA.frameLayout (readings pub) (readings mid) = dir := by
    rw [←shape]
    dsimp only [Directory.ISA.frameLayout]
    rw [kept 1 (by decide),kept 2 (by decide),kept 3 (by decide),kept 4 (by decide),
      kept 66 (by decide),kept 67 (by decide),kept 68 (by decide),kept 69 (by decide),kept 70 (by decide)]
  have offsets := img.occupied_offsets N cell aux siteID edgeID portID F net code fit original live
    head origin dir.description gap extent (readings mem) (readings mid) pref cap
  have hp : origin ≤ b₀.privatePairs := by dsimp [b₀,bases]; omega
  obtain ⟨fs,u,writer,cf⟩ := Directory.ISA.occupied_program_runs pub mac t mid dir base b₀.privatePairs b₀.livePairs
    extent bounds teams fields sites originals now ⟨(kept 8 (by decide)).trans dest,
      (kept 64 (by decide)).trans header.privatePairs,(kept 65 (by decide)).trans header.livePairs⟩
    offsets.1 offsets.2 room (by change head+70<base; omega) ⟨reserve.trans hp,reserve.trans lo⟩
  have joint := run.seq writer
  refine ⟨es,fs,t,u,mid,run,pref,writer,joint,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add ct cf
  · exact joint.unsigned_events (by decide)

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeISALocalRowPinnedBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall TeamContraction.JointHeader TeamContraction.ProcessorSlots
open PackedHistoryCircuit

variable {w : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {ext : Fin 81 → Word w}
variable {bits : List Bool} {m : Memory w}

/-- The real branch input already contains the chosen pins and common copy. -/
theorem BootPins.ofProfile {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {A : AdviceLayout} {rp : ReferencePacket w D} (p : ProfileOperands F f A rp pub bits m)
    (pins : rp.extension = ext) : BootPins pub f ext bits m :=
  ⟨p.frame.broadcast.1,p.frame.broadcast.2.1,p.frame.broadcast.2.2.2.2.2.2,fun j => (p.extension j).trans (congrFun pins j),p.header⟩

/-- The original boot state can be transported across writes outside its actual reads. -/
theorem BootPins.congr {m' : Memory w} (pins : BootPins pub f ext bits m)
    (fields : ∀ k ∈ [0,1,25], m' ((pub 0).val+k) = m ((pub 0).val+k))
    (extended : ∀ j : Fin 81, m' ((pub 0).val+31+j.val) = m ((pub 0).val+31+j.val))
    (copied : ∀ j : Fin bits.length, m' (f.dst+j.val) = m (f.dst+j.val)) : BootPins pub f ext bits m' :=
  ⟨(congrArg Fin.val (fields 0 (by simp))).trans pins.team,
    (congrArg Fin.val (fields 1 (by simp))).trans pins.teams,
    (congrArg Fin.val (fields 25 (by simp))).trans pins.saved,
    fun j => (extended j).trans (pins.extension j),fun j => (copied j).trans (pins.copy j)⟩

/-- Transport through a pass writing only above a common cutoff. -/
theorem BootPins.below {m' : Memory w} (pins : BootPins pub f ext bits m) {limit : ℕ}
    (frame : (pub 0).val+112 ≤ limit) (stream : f.dst+bits.length ≤ limit)
    (keep : ∀ a < limit, readings m' a = readings m a) : BootPins pub f ext bits m' := by
  apply pins.congr
  · intro k hk
    simp at hk
    exact Fin.ext (keep _ (by omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))
  · intro j
    exact Fin.ext (keep _ (by have := j.isLt; omega))

/-- Private-slot placement and the compacting delivery writer preserve the joint boot
operands, including the common-header bits beyond the primary frame. -/
theorem BootPins.placedDirectory {m' : Memory w} (pins : BootPins pub f ext bits m)
    (origin cableCount cells entries desc gap deliveries : ℕ) (rows : List Packing.Directory.Row)
    (place : (Packing.RoutingOutputs.privateLayout (pub 0).val origin cableCount cells entries desc gap).Image
      (readings m) entries (readings m'))
    (frame : (pub 0).val+112 ≤ origin) (stream : f.dst+bits.length ≤ origin)
    (before : (pub 0).val+112 ≤ deliveries) (copied : f.dst+bits.length ≤ deliveries)
    (apart : (pub 0).val+9 < f.dst ∨ f.dst+bits.length ≤ (pub 0).val+9) :
    BootPins pub f ext bits (Packing.Directory.ISA.publish m' (pub 0).val deliveries rows) := by
  have low (a : ℕ) (h : a < origin) : readings m' a = readings m a :=
    Packing.RoutingOutputs.private_before_ends place a (by dsimp [Packing.RoutingOutputs.bases]; omega)
  have prev := pins.below frame stream low
  apply prev.congr
  · intro k hk
    simp at hk
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))
  · intro j
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by have := j.isLt; omega))
  · intro j
    have := j.isLt
    exact Packing.CableTriples.published_outside m' _ _ _ _ (by omega) (.inl (by omega))

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryEvaluation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Evaluator GeometryAdvice

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- After the canonical nonzero evaluation tag, a physical startup run is characterized by
its actual dispatch events followed by a run of the selected body with the copied header. -/
theorem evaluation_startup_iff (f : BroadcastFrame) (body : Code) {s m pre z mz head ready saved es t mt}
    (start : Runs pub mac unitStartup s m pre z mz) (copy : Runs pub mac readBroadcast z mz head ready saved)
    (stable : f.Stable (readings ready)) (mode : (saved f.dst).val ≠ 0) :
    Runs pub mac (withStartup body) s m es t mt ↔
      ∃ gs, es = dispatchPrefix f saved pre head++gs ∧
        Runs pub mac body (Function.update ready 10 (saved f.dst)) saved gs t mt := by
  have select : selected f body saved = body := ite_eq_right mode
  have extend : ∃ E : Returns (selected f body saved) pub mac (Function.update ready 10 (saved f.dst)) saved ≃
      Returns (withStartup body) pub mac s m, ∀ v, (E v).val = (dispatchPrefix f saved pre head++v.val.1,v.val.2) :=
    ⟨startupReturnEquiv f body start copy stable,startupReturnEquiv_val f body start copy stable⟩
  rw [select] at extend
  obtain ⟨E,eq⟩ := extend
  constructor
  · intro h
    obtain ⟨v,hv⟩ := E.surjective ⟨(es,t,mt),h⟩
    have joined := (eq v).symm.trans (congrArg Subtype.val hv)
    obtain ⟨events,state⟩ := Prod.mk.inj joined
    refine ⟨v.val.1,events.symm,?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp state; exact v.property
  · rintro ⟨gs,rfl,go⟩
    let v : Returns body pub mac (Function.update ready 10 (saved f.dst)) saved := ⟨(gs,t,mt),go⟩
    have run := (E v).property
    rw [eq v] at run; exact run

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACubeArenaPreserveGroups
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube

/-- All public group tables start after the secondary header, packet and vertex banks. -/
theorem Layout.group_order (a : Layout) :
    a.header.header ≤ a.publicBase ∧ a.publicBase ≤ a.heads ∧ a.publicBase ≤ a.cableMean ∧
    a.publicBase ≤ a.dataMean ∧ a.publicBase ≤ a.widthBase ∧ a.publicBase ≤ a.ordinalBase ∧
    a.publicBase ≤ a.powerBase ∧ a.powerBase+(a.n+1) ≤ a.groupWeights ∧
    a.groupWeights ≤ a.teamTotals ∧ a.teamTotals ≤ a.ownerBase ∧
    a.ownerBase ≤ a.pairDirectory ∧ a.pairDirectory ≤ a.hostDirectory ∧ a.hostDirectory ≤ a.records := by
  dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,
    CubeHeaderInstall.bankStop,CubeHeaderInstall.Inputs.packetBase,Layout.heads,Layout.nodes,Layout.demands,
    Layout.cableMean,Layout.dataMean,Layout.widthBase,Layout.ordinalBase,Layout.powerBase,Layout.groupWeights,
    Layout.teamTotals,Layout.ownerBase,Layout.pairDirectory,Layout.hostDirectory,Layout.records]
  omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteDataLayouts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM

/-- Address ordering around the two native output directories. -/
theorem Layout.writer_order (a : Layout) :
    a.header.header+13 ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.groupWeights ∧
    a.groupWeights ≤ a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory ∧
    a.pairDirectory+3*a.alphabet^2 = a.hostDirectory ∧ a.hostDirectory+2*a.cells = a.records ∧
    a.records+7*a.maxRows ≤ a.pairBase ∧ a.pairBase ≤ a.stop := by
  obtain ⟨_,heads,_,_,_,_,power,_,_,_,_,_⟩ := a.group_order
  have hp : a.header.packetBase ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,CubeHeaderInstall.bankStop]
    omega
  dsimp only [CubeHeaderInstall.Inputs.packetBase] at hp
  refine ⟨by omega,?_,?_,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [Layout.groupWeights,Layout.powerBase,Layout.ordinalBase,Layout.widthBase,Layout.dataMean,
      Layout.cableMean,Layout.demands,Layout.nodes,Layout.heads]; omega
  · dsimp only [Layout.ownerBase,Layout.teamTotals]; omega
  · dsimp only [Layout.pairBase,TableLayout.reserveEnd]; omega
  · dsimp only [Layout.stop,Layout.cellBank]; omega

end RoutingISA.CubeArena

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

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryRoutingFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open Packing RoutingOutputs DiagonalResidueRAM

variable {w d : ℕ} (arena : StartupArena) (team : Fin arena.teams) (slot : ℕ) (p : ReferencePacket w d)
local notation "B" => arena.operands team slot p
variable {f : BroadcastFrame} {A : AdviceLayout}
variable {bits : List Bool} {bank : Bank w} {saved after : Memory w}

/-- Recover the routing and secondary control pointers from the 112 returned words
of either native bootstrap. The seven-word delivery reserve may precede the geometry. -/
theorem routing_frame_of_words (ops : PacketOperands) (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin edges cells entries live fresh reserve gates outputs width off ell : ℕ) (after : Memory w)
    (room : controlsBase origin edges cells entries live < 2^w) :
    let args := core other origin edges cells
    let pub := ops.bank args
    (∀ i : Fin 31, after ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    (∀ i : Fin 81, after ((pub 0).val+31+i.val) =
      Allocation.fields (controlsExtension old origin edges cells entries live) fresh reserve gates outputs width off ell i) →
    RoutingFrame (pub 0).val origin edges cells entries live old after := by
  intro args pub ordinary extended
  have c1 := (ordinary 6).trans (ops.bank_passthrough args 7 (by decide) (by decide))
  have c2 := (ordinary 7).trans (ops.bank_passthrough args 8 (by decide) (by decide))
  have c3 := (ordinary 11).trans (ops.bank_passthrough args 12 (by decide) (by decide))
  have ext (i : Fin 81) (skip : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108]) :
      after ((pub 0).val+(31+i.val)) = controlsExtension old origin edges cells entries live i := by
    rw [← Nat.add_assoc,extended,Allocation.fields_other _ _ _ _ _ _ _ _ i skip]
  have numeric := room
  dsimp [controlsBase,bases] at numeric
  constructor
  · constructor
    · exact (congrArg Fin.val c1).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c2).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val c3).trans (word_val _ _ (by omega))
    · exact (congrArg Fin.val (ext 33 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 34 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
    · exact (congrArg Fin.val (ext 56 (by decide))).trans (word_val _ _ (by dsimp [bases]; omega))
  · exact (congrArg Fin.val (ext 61 (by decide))).trans (word_val _ _ room)
  · intro i skip
    have geo : i.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    have ctl : i.val+31 ≠ 92 := fun eq => skip (by simp [eq])
    have routing : i.val+31 ∉ [64,65,87] := fun bad =>
      skip (by simp only [List.mem_cons] at bad ⊢; tauto)
    rw [Nat.add_assoc,ext i geo,controlsExtension_other _ _ _ _ _ _ _ ctl,extension_other _ _ _ _ _ _ routing]

/-- The routing pointers in the real public bank and selected reader extension feed
the original, live and end-offset tables through the complete signed native prefix.
No physical frame slot needs to be supplied separately at its end. -/
theorem routing_header {F : Pins.ProcessorFields (arena.operands team slot p).layout} (other : Arg → Word w) (old : Fin 81 → Word w) (origin edges cells entries live : ℕ)
    (reserve gates outputs width off ell : ℕ) (guess : ℕ → Bool) (fits : (B).Fits w)
    (room : controlsBase origin edges cells entries live < 2^w)
    {fresh : ℕ} (packed : p.extension = Allocation.fields (controlsExtension old origin edges cells entries live)
      fresh reserve gates outputs width off ell) :
    let args := core other origin edges cells
    let pub := (B).bank args
    JointHeader.BootHeaderState F f A p pub bits bank saved →
    (∀ j < arena.next, after j = Pins.preparedMemory (B).layout guess saved (B).layout.count j) →
    RoutingFrame arena.frame origin edges cells entries live old after := by
  intro args pub boot resident
  have base : (pub 0).val = arena.frame := (B).frameBase_word args fits
  obtain ⟨ordinary,extended⟩ := resident_frames arena team slot p guess base boot resident
  rw [packed] at extended
  exact base ▸ routing_frame_of_words (B) other old origin edges cells entries live fresh reserve gates outputs width off ell
    after room ordinary extended

/-- With the directory's length-only operands in the chosen extension, the real routing
header also supplies all five actual delivery dimensions. -/
theorem routing_directory {head origin edges cells live : ℕ} (old : Fin 81 → Word w) (D : Directory.Layout)
    (h : RoutingFrame head origin edges cells D.entries live (directoryFields old D) after)
    (room : D.entries < 2^w ∧ D.sites < 2^w ∧ D.block < 2^w ∧ D.description < 2^w ∧ D.fields-1 < 2^w) :
    Header head origin edges cells D.entries (readings after) ∧
      readings after (head+92) = controlsBase origin edges cells D.entries live ∧ DirectoryHeader D head after := by
  have atWord (i : Fin 81) (free : i.val+31 ∉ [64,65,87,92,96,97,98,99,100,101,104,105,106,107,108]) :
      (after (head+(31+i.val))).val = (directoryFields old D i).val := by
    simpa only [Nat.add_assoc] using congrArg Fin.val (h.other i free)
  refine ⟨h.header,h.control,?_,?_,?_,?_,?_⟩
  · exact (atWord 35 (by decide)).trans (word_val _ _ room.1)
  · exact (atWord 36 (by decide)).trans (word_val _ _ room.2.1)
  · exact (atWord 37 (by decide)).trans (word_val _ _ room.2.2.1)
  · exact (atWord 38 (by decide)).trans (word_val _ _ room.2.2.2.1)
  · exact (atWord 39 (by decide)).trans (word_val _ _ room.2.2.2.2)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteProfileInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing

variable {w d : ℕ} {P : Pins.Layout}

variable {f : BroadcastFrame} {pub : Arg → Word w} {guess : ℕ → Bool} {m after : Memory w}

/-- Agreement on the original input, frozen index and seven broadcast words suffices
to transfer the actual routing sources, independently of the other frame fields. -/
theorem ProfileRouteInputs.congr {F : Pins.ProcessorFields P} (src : ProfileRouteInputs F f pub guess m)
    (input : ∀ a < F.header.length, after a = m a)
    (pins : ∀ j < P.count, after (P.ibase+j) = m (P.ibase+j))
    (frame : ∀ k ∈ [0,1,2,3,4,5,25], after ((pub 0).val+k) = m ((pub 0).val+k)) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨fun a ha => (input a ha).trans (src.physical a ha),fun j hj => (pins j hj).trans (src.substituted j hj),?_⟩
  have eq (k : ℕ) (hk : k ∈ [0,1,2,3,4,5,25]) :
      frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
    congrArg Fin.val (frame k hk)
  simpa only [BroadcastFrame.At,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),
    eq 3 (by decide),eq 4 (by decide),eq 5 (by decide),eq 25 (by decide)] using src.broadcast

/-- A prepared native memory retains the original input and seven broadcast operands
and has exactly the selected pin array. This form applies also to a finite profile
startup that reads the broadcast without installing a reference packet. -/
theorem profileRouteInputs_of_prepared {F : Pins.ProcessorFields P} {fresh : ℕ}
    (input : F.ContainsInput m) (frame : f.At (readings pub) (readings m)) (sep : Pins.Separated P)
    (inputClear : PinClear P 0 F.header.length) (frameClear : PinClear P (pub 0).val 112)
    (tapeRoom : F.header.length ≤ fresh) (frameRoom : (pub 0).val+112 ≤ fresh)
    (pinRoom : P.ibase+P.count ≤ fresh)
    (resident : ∀ j < fresh, after j = Pins.preparedMemory P guess m P.count j) :
    ProfileRouteInputs F f pub guess after := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have keep := PinClear.read inputClear guess m x hx
    rw [Nat.zero_add] at keep
    exact (resident x (hx.trans_le tapeRoom)).trans (keep.trans (input x hx))
  · intro j hj
    exact (resident _ (by omega)).trans (Pins.preparedMemory_substitute P guess m sep le_rfl hj)
  · have keep (k : ℕ) (hk : k < 112) :
        frameField (readings pub) (readings after) k = frameField (readings pub) (readings m) k :=
      congrArg Fin.val ((resident ((pub 0).val+k) (by omega)).trans (PinClear.read frameClear guess m k hk))
    simpa only [BroadcastFrame.At,keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),
      keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 25 (by decide)] using frame

variable (a : StartupArena) (team : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
local notation "L" => PacketOperands.layout (a.operands team slot packet)

private theorem pinSeparated : Pins.Separated L := by
  have stride : (L).stride = a.stride := by
    change a.literal+(a.teams-1)*a.link+a.literal = 2*a.literal+(a.teams-1)*a.link
    omega
  apply Pins.Separated.of_intervals
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header
    omega
  · rw [stride]
    change a.frame ≤ a.frame+112+a.copied+a.header+a.count
    omega
  · exact .inl le_rfl

variable {F : Pins.ProcessorFields (a.operands team slot packet).layout}
variable {A : AdviceLayout} {bits : List Bool} {z : Bank w} {saved : Memory w}

/-- At any true geometry return, the signed boot and concrete prepared-memory
residence recover all three routing inputs for exactly that path's pin choices. -/
theorem profileRouteInputs_of_boot (base : (pub 0).val = a.frame)
    (boot : JointHeader.BootHeaderState F f A packet pub bits z saved)
    (resident : ∀ j < a.next, after j = Pins.preparedMemory L guess saved (L).count j) :
    ProfileRouteInputs F f pub guess after := by
  obtain ⟨input,fr,_,last⟩ := routeInput_room a team slot packet F
  have clear := arena_pin_clear a team slot packet
  exact profileRouteInputs_of_prepared boot.input boot.frame.broadcast (pinSeparated a team slot packet)
    (F.header_length ▸ clear.1) (base ▸ clear.2.1) (by omega) (base ▸ fr) last resident

/-- The low-memory part of the actual chosen-profile path certificate contains its
boot return and its own native substitution choices. -/
theorem BootResidence.routeInputs {k : ℕ} {mac : TeamOpcode.Macros w 8} {bank : Bank w}
    {initial : Memory w} {g : Fin k → Bool} (base : (pub 0).val = a.frame)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after) :
    ProfileRouteInputs F f pub (Pins.extendGuess g) after := by
  obtain ⟨_,_,_,_,boot,resident⟩ := path
  exact profileRouteInputs_of_boot a team slot packet base boot resident

/-- After the real private placement and directory publication, every word below
the first delivery record survives except the field where publication stores the count. -/
theorem directoryPublished_low {frame origin edges cells entries desc gap next : ℕ}
    {before placed : Memory w} (rows : List Directory.Row)
    (place : (RoutingOutputs.privateLayout frame origin edges cells entries desc gap).Image
      (readings before) entries (readings placed)) (room : next ≤ origin)
    (x : ℕ) (hx : x < next) (other : x ≠ frame+9) :
    Directory.ISA.publish placed frame next rows x = before x := by
  rw [CableTriples.published_outside placed frame next rows x other (Or.inl hx)]
  apply Fin.ext
  exact RoutingOutputs.private_before_ends place x (by dsimp [RoutingOutputs.bases]; omega)

/-- All physical source predicates hold on the memory from which the native
public group schedule starts. The delivery rows may have arbitrary contents. -/
theorem ProfileRouteInputs.atPublishedDirectory {origin edges cells entries desc gap : ℕ}
    {placed : Memory w} (src : ProfileRouteInputs F f pub guess m) (base : (pub 0).val = a.frame)
    (rows : List Directory.Row) (place : (RoutingOutputs.privateLayout a.frame origin edges cells entries desc gap).Image
      (readings m) entries (readings placed)) (room : a.next ≤ origin) :
    ProfileRouteInputs F f pub guess (Directory.ISA.publish placed a.frame a.next rows) := by
  obtain ⟨input,fr,ib,last⟩ := routeInput_room a team slot packet F
  apply src.congr
  · intro x hx
    rw [input] at hx
    exact directoryPublished_low rows place room x (by omega) (by omega)
  · intro j hj
    exact directoryPublished_low rows place room _ (by omega) (by omega)
  · intro k hk
    rw [base]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact directoryPublished_low rows place room _ (by omega) (by omega)

/-- The compact demand stream is compiled from the real placements at the end of the
private pass. This specializes the low-source proof to the exact pre-schedule state
published by the physical profile path. -/
theorem BootResidence.demandInputs {k origin edges cells gap : ℕ} {mac : TeamOpcode.Macros w 8}
    {bank : Bank w} {initial placed : Memory w} {g : Fin k → Bool}
    (base : (pub 0).val = a.frame) (D : Directory.Layout)
    (path : BootResidence (F := F) a team slot packet f A pub mac bits initial bank g after)
    (place : (RoutingOutputs.privateLayout a.frame origin edges cells D.entries D.description gap).Image
      (readings after) D.entries (readings placed)) (reserve : a.next+7*D.candidates ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    ProfileRouteInputs F f pub (Pins.extendGuess g) (Directory.ISA.publish placed a.frame a.next rows) := by
  intro tables rows
  exact (path.routeInputs a team slot packet base).atPublishedDirectory a team slot packet base rows place (by omega)

end PackedHistoryCircuit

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

/-- The actual ordinary and extended startup frame decodes the intended directory layout.
The native program writes its seven-word rows at the beginning of the reserved workspace. -/
theorem decoded_demand_header {W : ℕ} (D : Directory.Layout) (B : PacketOperands)
    (other : Arg → Word W) (base origin edges cells : ℕ) (mem : Memory W)
    (dims : D.teams = B.layout.teams ∧ D.processors = B.layout.processors ∧
      D.literal = B.layout.literal ∧ D.link = B.layout.link)
    (fit : B.Fits W) (baseFit : base < 2^W) (fields : 0 < D.fields) :
    let args := core (withDemandBase other base) origin edges cells
    let pub := B.bank args
    (∀ i : Fin 31, mem ((pub 0).val+i.val) = pub (Fin.ofNat 32 (i.val+1))) →
    DirectoryHeader D (pub 0).val mem →
    Directory.ISA.frameLayout (readings pub) (readings mem) = D ∧
      frameField (readings pub) (readings mem) 8 = base := by
  intro args pub stored ext
  have first (i : Fin 31) : frameField (readings pub) (readings mem) i.val =
      readings pub (Fin.ofNat 32 (i.val+1)) := congrArg Fin.val (stored i)
  have r1 : frameField (readings pub) (readings mem) 1 = D.teams :=
    (first 1).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 2 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.1.symm)
  have r2 : frameField (readings pub) (readings mem) 2 = D.processors :=
    (first 2).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 3 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.1.symm)
  have r3 : frameField (readings pub) (readings mem) 3 = D.literal :=
    (first 3).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 4 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.1.symm)
  have r4 : frameField (readings pub) (readings mem) 4 = D.link :=
    (first 4).trans ((OAI.Computability.BorderVNP.TeamContraction.ProcessorSlots.read_claim B args 5 rfl (fit _ (by simp [PacketOperands.values]))).trans dims.2.2.2.symm)
  refine ⟨?_,?_⟩
  · dsimp only [Directory.ISA.frameLayout]
    rw [r1,r2,r3,r4]
    have high : frameField (readings pub) (readings mem) 70+1 = D.fields :=
      (congrArg (·+1) ext.fields).trans (Nat.sub_add_cancel fields)
    change ⟨D.teams,D.processors,D.literal,D.link,_,_,_,_,_⟩ = D
    rw [high]
    change ⟨D.teams,D.processors,D.literal,D.link,readings mem ((pub 0).val+67),
      readings mem ((pub 0).val+68),readings mem ((pub 0).val+69),readings mem ((pub 0).val+66),D.fields⟩ = D
    rw [ext.sites,ext.block,ext.description,ext.entries]
  · refine (first 8).trans ?_
    change (B.bank args 9).val = base
    rw [B.bank_passthrough args 9 (by decide) (by decide)]
    change (withDemandBase other base 9).val = base
    rw [withDemandBase, Function.update_self,word_val _ _ baseFit]

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteChosenPins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots Packing LocalRow

variable {w d k : ℕ} (start : StartupArena) (u : Fin start.teams) (slot : ℕ) (packet : ReferencePacket w d)
variable {F : Pins.ProcessorFields (start.operands u slot packet).layout} {f : BroadcastFrame} {A : AdviceLayout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bits : List Bool} {bank : Bank w}
variable {initial profile : Memory w} {g : Fin k → Bool}

/-- The same returning path carries all physical startup operands through its
own signed substitutions and guarded geometry evaluation. -/
theorem BootResidence.profileOperands
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header) :
    ProfileOperands F f A packet pub bits profile := by
  obtain ⟨_,_,saved,_,boot,resident⟩ := path
  obtain ⟨input,fr,_,_⟩ := routeInput_room start u slot packet F
  obtain ⟨inputClear,frameClear,copyClear⟩ := arena_pin_clear start u slot packet
  have prep := (ProfileOperands.from_boot boot).prepared (Pins.extendGuess g)
    (F.header_length ▸ inputClear) (base ▸ frameClear) (dst ▸ length ▸ copyClear)
  have copyRoom : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  refine ⟨fun j hj => (resident j (by omega)).trans (prep.input j hj),prep.frame.congr ?_,?_,?_⟩
  · intro i hi
    exact congrArg Fin.val (resident ((pub 0).val+i) (by omega))
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.extension i)
  · intro i
    exact (resident _ (by have := i.isLt; omega)).trans (prep.header i)

/-- The true reference packet reaches the subsequent public cube scheduler with
its extension intact and with the copied declaration still at its original
broadcast address. The compact rows use the native private and live placements. -/
theorem BootResidence.publishedPins {origin edges cells gap : ℕ} {placed : Memory w}
    (path : BootResidence (F := F) start u slot packet f A pub mac bits initial bank g profile)
    (base : (pub 0).val = start.frame) (dst : f.dst = start.broadcastBase) (length : bits.length = start.header)
    (D : Directory.Layout) (place : (RoutingOutputs.privateLayout start.frame origin edges cells
      D.entries D.description gap).Image (readings profile) D.entries (readings placed)) (room : start.next ≤ origin) :
    let tables := RoutingOutputs.bases origin edges cells D.entries
    let rows := D.directory (Directory.ISA.placement (readings placed) tables.privatePairs)
      (Directory.ISA.placement (readings placed) tables.livePairs)
    BootPins pub f packet.extension bits (Directory.ISA.publish placed start.frame start.next rows) := by
  intro tables rows
  have pins := BootPins.ofProfile (path.profileOperands start u slot packet base dst length) rfl
  have frame := (routeInput_room start u slot packet F).2.1
  have copied : f.dst+bits.length ≤ start.next := by
    rw [dst,length]
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase
    omega
  have apart : (pub 0).val+9 < f.dst := by
    rw [base,dst]
    unfold StartupArena.broadcastBase StartupArena.dense
    omega
  rw [← base] at place ⊢
  exact pins.placedDirectory origin edges cells D.entries D.description gap start.next rows place
    (by omega) (copied.trans room) (base ▸ frame) copied (Or.inl apart)

end PackedHistoryCircuit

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

variable {w : ℕ}

/-- At the five scheduler pointer positions the complete public argument bank has the
actual cube-arena values, even after the geometry and reference-packet encoders. -/
theorem pinnedTablePointers (arena : SignedTaskArena.Layout) (B : PacketOperands) (frame count : ℕ)
    (other : Arg → Word w) (origin edges cells : ℕ) (m : Memory w)
    (room : arena.cube.stop < 2^w) :
    let pub := B.bank (core (arena.routeBank frame other) origin edges cells)
    (∀ j ∈ [12,16,17,18,20], m (frame+j) = pub (Fin.ofNat 32 (j+1))) →
      TablePointers (arena.cube.table frame count) (readings m) := by
  intro pub hw
  let tab := arena.cube.table frame count
  have endRoom : arena.cube.pairBase < 2^w := by
    have low : arena.cube.pairBase ≤ arena.cube.stop := by
      unfold CubeArena.Layout.stop CubeArena.Layout.cellBank
      omega
    exact low.trans_lt room
  have fit : tab.records < 2^w ∧ tab.widths < 2^w ∧ tab.offsets < 2^w ∧ tab.used < 2^w ∧ tab.ordinals < 2^w := by
    dsimp only [tab,CubeArena.Layout.table,TableLayout.reserve]
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd] at endRoom
    omega
  have atArg (j : ℕ) (hj : j ∈ [12,16,17,18,20]) (ptr : ℕ)
      (key : arena.bootOperand frame (j+1) = some ptr) (bound : ptr < 2^w) :
      readings m (frame+j) = ptr := by
    have h := congrArg Fin.val (hw j hj)
    have lo : 7 ≤ (Fin.ofNat 32 (j+1)).val := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    have hi : (Fin.ofNat 32 (j+1)).val ≤ 21 := by simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> decide
    change (m (frame+j)).val = _
    rw [h,show pub _ = core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) from
      B.bank_passthrough _ _ lo hi]
    have no : core (arena.routeBank frame other) origin edges cells (Fin.ofNat 32 (j+1)) =
        arena.routeBank frame other (Fin.ofNat 32 (j+1)) := by
      simp at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
    have val : (Fin.ofNat 32 (j+1)).val = j+1 := Nat.mod_eq_of_lt (by simp at hj; omega)
    rw [no,SignedTaskArena.Layout.routeBank,val,key]
    exact Nat.mod_eq_of_lt bound
  exact ⟨atArg 12 (by decide) _ rfl fit.1,atArg 16 (by decide) _ rfl fit.2.1,
    atArg 17 (by decide) _ rfl fit.2.2.1,atArg 18 (by decide) _ rfl fit.2.2.2.1,
    atArg 20 (by decide) _ rfl fit.2.2.2.2⟩

/-- The allocated startup's complete pin/profile computation preserves all five encoded
pointers in the genuine reached RAM. -/
theorem pinnedTablePointers_of_profile {d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena)
    (team : Fin start.teams) (slot count : ℕ) (p : ReferencePacket w d) (other : Arg → Word w)
    (origin edges cells : ℕ) (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout}
    {bits : List Bool} {bank : Bank w} {saved after : Memory w} (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice p pub bits bank saved →
      (∀ j < start.next, after j = Pins.preparedMemory B.layout guess saved B.layout.count j) →
        TablePointers (task.cube.table start.frame count) (readings after) := by
  intro B pub fitted F boot resident
  have base : (pub 0).val = start.frame := B.frameBase_word _ fitted
  have kept := (PackedHistoryCircuit.resident_frames start team slot p guess base boot resident).1
  apply pinnedTablePointers task B start.frame count other origin edges cells after room
  intro j hj
  have hj' : j < 31 := by simp at hj; omega
  simpa only [base] using kept ⟨j,hj'⟩

/-- Only the five indicated addresses are needed when a later native pass overwrites other core fields. -/
theorem TablePointers.transfer {tab : TableLayout} {m m' : ℕ → ℕ} (p : TablePointers tab m)
    (keep : ∀ j ∈ [12,16,17,18,20], m' (tab.frame+j) = m (tab.frame+j)) : TablePointers tab m' :=
  ⟨(keep 12 (by decide)).trans p.records,(keep 16 (by decide)).trans p.widths,
    (keep 17 (by decide)).trans p.offsets,(keep 18 (by decide)).trans p.used,(keep 20 (by decide)).trans p.ordinals⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRouteJointPacket
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA CubeHeaderInstall Packing RoutingOutputs GeometryAdvice

variable {w : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- The natural-valued tally frame already contains each original cube operand.
A second cube overlay recovers the same stored machine word, including its residue. -/
theorem cube_over_signed (task : SignedTaskArena.Layout) (raw team subtotalWidth : ℕ) (old : Fin 81 → Word w) :
    task.cube.extension (task.extension raw team subtotalWidth old) = task.extension raw team subtotalWidth old := by
  have repack (x : Word w) : TeamTapeInputEmit.word w x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  funext i
  fin_cases i <;> first | rfl | exact (repack (TeamTapeInputEmit.word w _)).symm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
/-- Geometry/placement and static cube/header overlays commute on every one of
the 81 positions. This calculation depends only on the published address layout. -/
private theorem commute (ar : CubeArena.Layout) (old : Fin 81 → Word w) (D : Directory.Layout)
    (origin edges cells header d a bc blocks profile cap : ℕ) :
    pinFields (ar.extension (routingExtension old D origin edges cells)) header d a bc blocks profile cap =
      routingExtension (pinFields (ar.extension old) header d a bc blocks profile cap) D origin edges cells := by
  funext i
  fin_cases i <;> rfl

/-- The chosen packet is exactly the extension required by the profile's geometry,
private placement, and populated directory. Its remaining words are the same
tally/cube packet with the secondary cube bootstrap operands installed. -/
theorem signedProfileExtension_geometry (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
    (D : Directory.Layout) (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ) :
    signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell =
      Allocation.fields (controlsExtension (directoryFields
        (pinFields (task.extension raw team subtotalWidth old) (Allocation.stop fresh profile gates outputs width w)
          task.cube.header.d (task.cube.n+1) (task.cube.h*task.cube.b) task.cube.header.blocks profile
          (Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)) D)
        origin edges cells D.entries (D.teams*D.sites)) fresh profile gates outputs width off ell := by
  unfold signedProfileExtension jointFields
  rw [commute,cube_over_signed]
  rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeRoutePublishedPointers
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

variable {w d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena) (team : Fin start.teams)
variable (slot : ℕ) (p : ReferencePacket w d)

/-- The true time-zero public scalar choices are still the routing table pointers at the
entry of the group schedule, after private placement and publishing the compacted delivery rows. -/
theorem BootResidence.demandPointers {k entries desc gap : ℕ} (count : ℕ) (other : Arg → Word w)
    (origin edges cells : ℕ) {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial after placed : Memory w} {g : Fin k → Bool}
    (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F := F) start team slot p f advice pub mac bits initial bank g after →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings after) entries (readings placed) →
      start.next ≤ origin → ∀ rows : List Directory.Row,
      TablePointers (task.cube.table start.frame count) (readings (Directory.ISA.publish placed start.frame start.next rows)) := by
  intro B pub fits F history placement reserve rows
  obtain ⟨_,_,_,_,boot,resident⟩ := history
  have old := pinnedTablePointers_of_profile task start team slot count p other origin edges cells
    (Pins.extendGuess g) room fits boot resident
  apply old.transfer
  intro j hj
  have small : j < 112 ∧ j ≠ 9 := by simp at hj; omega
  have low : start.frame+j < start.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  exact congrArg Fin.val (directoryPublished_low rows placement reserve (start.frame+j) low (fun eq => small.2 (Nat.add_left_cancel eq)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublishedInputs
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs LocalRow

variable {w d : ℕ} (task : SignedTaskArena.Layout) (a : StartupArena) (u : Fin a.teams)
    (slot : ℕ) (p : ReferencePacket w d)

/-- Updating ordinary operand nine to the seven-word demand stream commutes
with installing the cube's allocator controls. -/
theorem withDemandBase_routeBank (other : Arg → Word w) (next : ℕ) :
    withDemandBase (task.routeBank a.frame other) next = task.routeBank a.frame (withDemandBase other next) := by
  funext j
  by_cases h : j=9
  · subst j
    simp [withDemandBase,SignedTaskArena.Layout.routeBank,SignedTaskArena.Layout.bootOperand,CubeArena.Layout.bootOperand]
  · simp only [withDemandBase,Function.update_of_ne h,SignedTaskArena.Layout.routeBank]

variable {k : ℕ} {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial prof placed : Memory w} {g : Fin k → Bool}

set_option maxHeartbeats 1200000 in
/-- The actual writer's demand-base update and directory publication preserve
the copied pin source, reference packet, raw header and all five table pointers.
The pointer count can be chosen later from the real published descriptors. -/
theorem BootResidence.signedPublishedInputs (other : Arg → Word w) (origin edges cells gap : ℕ)
    (dir : Directory.Layout) (dst : f.dst=a.broadcastBase) (len : bits.length=a.header)
    (room : task.cube.stop<2^w) (reserve : a.next+7*dir.candidates≤origin) :
    let B := a.operands u slot p
    let pub := B.bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin edges cells)
    let pl := privateLayout a.frame origin edges cells dir.entries dir.description gap
    let tabs := bases origin edges cells dir.entries
    let rows := dir.directory (Directory.ISA.placement (readings placed) tabs.privatePairs)
      (Directory.ISA.placement (readings placed) tabs.livePairs)
    let out := Directory.ISA.publish placed a.frame a.next rows
    B.Fits w → ∀ (F : Pins.ProcessorFields B.layout),
    BootResidence (F:=F) a u slot p f advice pub mac bits initial bank g prof →
    pl.Image (readings prof) dir.entries (readings placed) →
    ProfileRouteInputs F f pub (Pins.extendGuess g) out ∧ BootPins pub f p.extension bits out ∧
      F.header.length=(pub 0).val ∧ ∀ count, TablePointers (task.cube.table a.frame count) (readings out) := by
  intro B pub pl tabs rows out fits F path img
  have base : (pub 0).val=a.frame := B.frameBase_word _ fits
  refine ⟨path.demandInputs a u slot p base dir img reserve,
    path.publishedPins a u slot p base dst len dir img ((Nat.le_add_right ..).trans reserve),
    (routeInput_room a u slot p F).1.trans base.symm,?_⟩
  have same : pub = B.bank (core (task.routeBank a.frame (withDemandBase other a.next)) origin edges cells) :=
    congrArg (fun reg => B.bank (core reg origin edges cells)) (withDemandBase_routeBank task a other a.next)
  rw [same] at path
  intro count
  exact path.demandPointers task a u slot p count (withDemandBase other a.next) origin edges cells room fits img
    ((Nat.le_add_right ..).trans reserve) rows

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeCanonicalBoot
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator

variable {w d k : ℕ}

/-- Compare the genuine geometric result after a prescribed local pin with the result
of the complete profiled startup on those very bits. The signed processor, boot trace,
initial memory and pin indices agree at the machine instruction level. -/
theorem profile_at_pin_return (f : BroadcastFrame) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {es z saved} (boot : Runs pub mac JointHeader.bootHeader s initial es z saved)
    (stable : f.Stable (readings z)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geo : Returns GeometryAdvice.reconstruct pub mac (pins b).val.2.1 (pins b).val.2.2) :
    (profile b).val.2 = geo.val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices = [] ∧
      traceCost (profile b).val.1 = traceCost es + 2 + traceCost (pins b).val.1 + traceCost geo.val.1 := by
  obtain ⟨u,mu,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  let front := dispatchPrefix f saved pre head
  let all : Returns (withStartup pinGeometry) pub mac s initial :=
    ⟨(front++((pins b).val.1++geo.val.1),geo.val.2),
      (evaluation_startup_iff f pinGeometry start copy stable positive).mpr
        ⟨_,rfl,(pins b).property.seq geo.property⟩⟩
  have noFront : front.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    have small := (dispatchPrefix_effects f start copy).1.choices e he
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  obtain ⟨a,eq⟩ := profile.surjective all
  have stream := guesses a
  rw [eq] at stream
  change (front++((pins b).val.1++geo.val.1)).flatMap TeamRAM.Event.choices = List.ofFn a at stream
  simp only [List.flatMap_append,noFront,streams,List.nil_append] at stream
  have lengths := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at lengths
  have rest : geo.val.1.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [rest,List.append_nil] at stream
  have same := List.ofFn_injective stream
  subst a
  refine ⟨congrArg (fun p => p.val.2) eq,rest,?_⟩
  rw [eq]
  change traceCost (front++((pins b).val.1++geo.val.1)) = _
  simp only [front,dispatchPrefix,traceCost,RAMBuckets.cost_append]
  change (traceCost pre+(traceCost head+2))+(traceCost (pins b).val.1+traceCost geo.val.1) =
    (traceCost pre+traceCost head)+2+traceCost (pins b).val.1+traceCost geo.val.1
  omega

variable {dim box lanes selectors symbols R r t link inner n : ℕ} {Edge : Type}

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenPinPublication
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit Packing

variable {w k : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
    (boot : Runs pub mac JointHeader.bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)

include boot stable positive pinChoices readChoices in
/-- Decompose the complete profile run on its selected Boolean pin. The
geometry finishes at exactly the returned RAM and registers, with its
entire clock accounted for before any group or private call. -/
theorem chosenGeometryAfterPin (v : Fin k → Bool) :
    ∃ geo : Returns GeometryAdvice.reconstruct pub mac (pins v).val.2.1 (pins v).val.2.2,
      geo.val.2 = (profile v).val.2 ∧ geo.val.1.flatMap TeamRAM.Event.choices=[] ∧
        traceCost (profile v).val.1 = traceCost trace+2+traceCost (pins v).val.1+traceCost geo.val.1 := by
  obtain ⟨z,m,pre,head,rfl,start,copy⟩ := Runs.seq_iff.mp boot
  obtain ⟨rest,shape,tail⟩ := (evaluation_startup_iff f pinGeometry start copy stable positive).mp (profile v).property
  obtain ⟨r,mem,ps,gs,split,prepare,read⟩ := Runs.seq_iff.mp tail
  let chosen : Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved := ⟨(ps,r,mem),prepare⟩
  obtain ⟨a,ha⟩ := pins.surjective chosen
  have events : (pins a).val.1 = ps := congrArg (fun t => t.val.1) ha
  have exactPin : ps.flatMap TeamRAM.Event.choices = List.ofFn a := events ▸ pinChoices a
  have none : (dispatchPrefix f saved pre head).flatMap TeamRAM.Event.choices = [] :=
    List.flatMap_eq_nil_iff.mpr fun e he => List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero ((dispatchPrefix_effects f start copy).1.choices e he))
  have stream := readChoices v
  rw [shape,split,List.flatMap_append,none,List.nil_append,List.flatMap_append,exactPin] at stream
  have len := congrArg List.length stream
  simp only [List.length_append,List.length_ofFn] at len
  have silent : gs.flatMap TeamRAM.Event.choices = [] := List.length_eq_zero_iff.mp (by omega)
  rw [silent,List.append_nil] at stream
  obtain rfl := List.ofFn_injective stream
  have pair : (pins a).val.2 = (r,mem) := congrArg (fun t => t.val.2) ha
  have actual : Runs pub mac GeometryAdvice.reconstruct (pins a).val.2.1 (pins a).val.2.2 gs
      (profile a).val.2.1 (profile a).val.2.2 := by
    rw [pair]
    exact read
  let geo : Returns GeometryAdvice.reconstruct pub mac (pins a).val.2.1 (pins a).val.2.2 :=
    ⟨(gs,(profile a).val.2),actual⟩
  exact ⟨geo,rfl,silent,(profile_at_pin_return f (start.seq copy) stable positive pins pinChoices profile readChoices a geo).2.2⟩

include boot stable positive pinChoices readChoices in
/-- A fitted placement and publication on the profile's output give the two
actual consecutive stage returns on that pin, with the same intermediate and
final RAM, even before the group scheduler has run. -/
theorem chosenPin_publication (v : Fin k → Bool) {es fs mid placed after published}
    (place : Runs pub mac PrivatePlacement.program (profile v).val.2.1 (profile v).val.2.2 es mid placed)
    (publish : Runs pub mac Directory.ISA.program mid placed fs after published) :
    ∃ epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2,
    ∃ dir : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2,
      epoch.val.2=(mid,placed) ∧ dir.val=(fs,after,published) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ dir.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost dir.val.1 =
        traceCost (profile v).val.1+traceCost es+traceCost fs := by
  obtain ⟨geo,endState,silent,cost⟩ := chosenGeometryAfterPin f boot stable positive pins pinChoices profile readChoices v
  have first := geo.property
  change Runs pub mac GeometryAdvice.reconstruct _ _ geo.val.1 (geo.val.2).1 (geo.val.2).2 at first
  rw [endState] at first
  let epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2 :=
    ⟨(geo.val.1++es,mid,placed),first.seq place⟩
  have ep : es.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (place.unsigned_events (by decide) a ha).1
  have de : fs.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun a ha => (publish.unsigned_events (by decide) a ha).1
  refine ⟨epoch,⟨(fs,after,published),publish⟩,rfl,rfl,?_,de,?_⟩
  · change (geo.val.1++es).flatMap TeamRAM.Event.choices=[]
    simp only [List.flatMap_append,silent,ep,List.nil_append]
  · change _ + traceCost (geo.val.1++es) + traceCost fs = _
    rw [Transmission.cost_append,cost]
    omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedDemandPublication
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- The same true terminal image produces the two native publication runs, their
time bound, their exact final RAM, and the bounded sparse writer for this team.
The global addressing extent and the local cell stride can be charged separately. -/
theorem signed_publication {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile : Memory w}
    (guess : ℕ → Bool) (extent : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next+7*dir.candidates ≤ origin → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → dir.link=arena.link → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings profile) →
    DirectoryHeader dir arena.frame profile →
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
    readings profile (arena.frame+92) = controls → readings profile (controls+8) = gap →
    controls+8 < 2^w → 0 < dir.teams → dir.processors ≤ dir.sites → dir.entries ≤ dir.teams*dir.sites →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir pl.raw lo extent) < 2^w →
    ∃ (es fs : List (TeamRAM.Event w)) (r₁ r₂ : Bank w) (mid : Memory w),
      let pp := Directory.ISA.placement (readings mid) pl.raw
      let lp := Directory.ISA.placement (readings mid) lo
      let final := Directory.ISA.publish mid arena.frame arena.next (dir.directory pp lp)
      Runs pub mac PrivatePlacement.program reg profile es r₁ mid ∧
      pl.Fits w (readings profile) ∧ pl.Image (readings profile) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program r₁ mid fs r₂ final ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) reg profile (es++fs) r₂ final ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e ∈ es++fs, e.choices = [] ∧ e.sign = .plus) ∧
      ∃ writer : SlottedWriter task.cube dir pp lp B.layout pub mid arena.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
          writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j)))) := by
  intro B args pub pl lo sc sw si fits reserve recordsFit host rawRoom dt dp dl link fieldsPos tail bound
    localCap fields boot resident img header directory controls ptr gapAt controlRoom teams sites originals globalCap enough
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fits
  have start : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have prior : arena.next ≤ origin := (Nat.le_add_right ..).trans reserve
  have low : lo ≤ controls := by dsimp only [lo,controls,controlsBase]; omega
  have o : origin ≤ lo := by dsimp only [lo,bases]; omega
  have nextFit : arena.next < 2^w := (prior.trans (o.trans low)).trans_lt (by omega)
  let live₀ := live ∘ finProdFinEquiv.symm
  let num := Directory.ISA.placementBound dir pl.raw lo extent
  have small : num < 2^w := by
    refine lt_of_le_of_lt ?_ enough
    change num ≤ Directory.ISA.wordBound num
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (num^4),Nat.zero_le (num^3),Nat.zero_le (num^2)]
  have extentRoom : extent < 2^w := (show extent ≤ num by dsimp only [num,Directory.ISA.placementBound]; omega).trans_lt small
  have frameRoom : arena.frame+92 < 2^w := by omega
  have fr := (resident_frames arena u slot packet guess same boot resident).1
  have dims : dir.teams=B.layout.teams ∧ dir.processors=B.layout.processors ∧
      dir.literal=B.layout.literal ∧ dir.link=B.layout.link := ⟨dt,dp,dl,link⟩
  obtain ⟨shape,base⟩ := decoded_demand_header dir B (task.routeBank arena.frame other) arena.next origin
    task.cube.cables task.cube.cells profile dims fits nextFit fieldsPos fr (same ▸ directory)
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original live₀ arena.frame origin
    dir.description gap (readings profile) frameRoom (ptr ▸ controlRoom) (low.trans_lt (by omega))
    (fun c => (globalCap c).trans_lt extentRoom)
  have made := img.publish_directory dir N cell aux siteID edgeID portID F net ids wireFit original live₀ origin
    arena.next gap extent pub mac reg profile (same ▸ header) shape base (by rw [same,ptr]; exact gapAt)
    (by rw [same,ptr]; exact controlRoom) (by rw [same]; omega) reserve bound teams fieldsPos sites originals globalCap enough
  rw [same] at made
  obtain ⟨es,fs,r₁,r₂,mid,first,middle,second,both,cost,events⟩ := made
  refine ⟨es,fs,r₁,r₂,mid,first,ready,middle,second,both,cost,events,?_⟩
  refine ⟨signedSlottedWriter task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    arena u slot packet other origin gap guess fits prior nextFit recordsFit host rawRoom dt dp dl fieldsPos tail
    bound localCap boot resident img ready middle,?_⟩
  intro key
  cases key <;> rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedPublicationFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice
open scoped Classical

/-- The global demand-table address bound covers each scalar in the directory
frame, including the occupied extent and the supplied-bit block length. -/
theorem publication_dimensions {w : ℕ} (dir : Directory.Layout) (pb lb extent : ℕ)
    (fields : dir.fields≤2) (wordFit : 1<2^w)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir pb lb extent) < 2^w) :
    dir.entries < 2^w ∧ dir.sites < 2^w ∧ dir.block < 2^w ∧ dir.description < 2^w ∧ dir.fields-1 < 2^w := by
  let M := Directory.ISA.placementBound dir pb lb extent
  have small : M < 2^w := by
    apply lt_of_le_of_lt _ room
    change M ≤ Directory.ISA.wordBound M
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)]
  dsimp only [M,Directory.ISA.placementBound,Directory.Layout.candidates] at small
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Read the actual host address, complete directory dimensions and geometry
control bank from the single combined signed extension on this returning pin.
All 31 ordinary operands and the booked pair/host intervals use the original
native bootstrap and the same live geometry directory. -/
theorem signed_publication_fields {w d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (arena : StartupArena) (u : Fin arena.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw team subtotalWidth fresh reserve gates outputs width off ell extent : ℕ)
    (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool}
    {z : Bank w} {saved after : Memory w} :
    let B := arena.operands u slot packet
    let args := withDemandBase (task.routeBank arena.frame other) arena.next
    let pub := B.bank (core args origin task.cube.cables task.cube.cells)
    let live := dir.teams*dir.sites
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries live
    let addr := bases origin task.cube.cables task.cube.cells dir.entries
    packet.extension = signedProfileExtension task old dir origin task.cube.cables task.cube.cells raw team
      subtotalWidth fresh reserve gates outputs width off ell →
    controls+8 < 2^w → 1<2^w → dir.fields≤2 → task.cube.stop < 2^w →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir addr.privatePairs addr.livePairs extent) < 2^w →
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice packet pub hdr z saved →
    (∀ i < arena.next, after i=Pins.preparedMemory B.layout guess saved B.layout.count i) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings after) ∧
      readings after (arena.frame+92)=controls ∧ DirectoryHeader dir arena.frame after ∧
      (packet.extension (41 : Fin 81)).val=task.cube.hostDirectory := by
  intro B args pub live controls addr installed ctrl word fields cubeFit room fits F boot resident
  have packed := installed.trans (signedProfileExtension_geometry task old dir origin task.cube.cables
    task.cube.cells raw team subtotalWidth fresh reserve gates outputs width off ell)
  have frame := routing_header arena u slot packet args _ origin task.cube.cables task.cube.cells dir.entries live
    reserve gates outputs width off ell guess fits (by change controls < 2^w; omega) packed boot resident
  obtain ⟨header,ptr,dimensions⟩ := routing_directory _ dir frame
    (publication_dimensions dir addr.privatePairs addr.livePairs extent fields word room)
  refine ⟨header,ptr,dimensions,?_⟩
  rw [installed]
  change task.cube.hostDirectory % 2^w = task.cube.hostDirectory
  apply Nat.mod_eq_of_lt
  have start : task.cube.hostDirectory ≤ task.cube.records := by unfold CubeArena.Layout.records; omega
  have pair : task.cube.records ≤ task.cube.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  exact (start.trans (pair.trans (show task.cube.pairBase ≤ task.cube.stop by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega))).trans_lt cubeFit

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProfilePublishedLabels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {w : ℕ}

/-- Every occupied natural descriptor from the slotted writer is encoded
without wrapping, by its own real key and the size of that key's cell. -/
theorem slotted_row_words {a : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (write : SlottedWriter a D pp lp pins pub mid base cell id width)
    (teams : D.teams ≤ 2^w) (procs : D.processors ≤ 2^w) (fields : D.fields ≤ 2^w)
    (literal : D.literal<2^w) (cells : a.cells ≤ 2^w) (stride : a.cellStride ≤ 2^w) :
    ∀ i : Fin (D.directory pp lp).length,∀ j ∈ (D.directory pp lp)[i.val].words,j<2^w := by
  apply D.populated_words_fit_of_slabs pp lp write.destinations write.fields write.tailRoom teams procs fields literal
  · intro key
    rw [write.placement.entry]
    exact (cell (write.placement.key key)).isLt.trans_le cells
  · intro key
    rw [write.placement.entry,←write.placement.width_eq]
    exact (DataSlabs.base_end_le cell id width (write.placement.key key)).trans ((write.slabs _).trans stride)

/-- The public cells, cable endpoints and receiving rows read by the
actual chooser after publication. The equivalence of cell IDs is the
canonical cast by the computed count, so separate exterior runs can use it. -/
theorem slotted_label_placement {D s t d k b : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin t)
    (F : Fields s a.cables t a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w) :
    let head := (pub 0).val
    let h := privateLayout head origin a.cables a.cells dir.entries dir.description gap
    let tables := bases origin a.cables a.cells dir.entries
    let pp := ISA.placement (readings mid) h.raw
    let lp := ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let m := readings (ISA.publish mid head base rows)
    let l := LabelIndex.layout head m
    ∀ {I : Type*} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins},
    SlottedWriter a dir pp lp pins pub mid base sc sid sw →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before) →
    h.Image (readings before) dir.entries (readings mid) → h.Fits w (readings before) →
    Header head origin a.cables a.cells dir.entries (readings before) →
    base+7*dir.candidates ≤ origin → origin < 2^w →
    dir.teams ≤ 2^w → dir.processors ≤ 2^w → dir.fields ≤ 2^w → dir.literal<2^w →
    a.cells ≤ 2^w → a.cellStride ≤ 2^w →
    ∃ (count : l.cells=a.cells) (ep : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (del : Fin rows.length ≃ Fin l.deliveryCount) (recv : Fin rows.length → Fin a.cells),
      (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro head h tables pp lp rows m l I _ sc sid sw pins write img placed fit headWords span hi
    teams procs fields literal cells stride
  have num : rows.length ≤ dir.candidates := dir.directory_length_le pp lp
  have low := write.rawStart
  change head+112 ≤ base at low
  have early : head+11 < origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows headWords src early (by omega) placed (by omega)
  change l.cables=origin at ca
  change l.cableCount=a.cables at cc
  change l.deliveries=base at de
  change l.deliveryCount=rows.length at rc
  change l.cells=a.cells at cn
  let named : LabelIndex.Layout := {l with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=rows.length,cells:=a.cells}
  have same : named=l := by dsimp only [named]; rw [←ca,←cc,←de,←rc,←cn]
  obtain ⟨recv,atCell,ep,del,matchRows⟩ := after_private_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk widthFit positive dir original live liveWidth write.destinations head gap (readings before) mid
    img placed fit rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr (by change base+7*rows.length ≤ origin; omega)) (slotted_row_words write teams procs fields literal cells stride)
  let witness (v : LabelIndex.Layout) := ∃ (count : v.cells=a.cells) (ep : Endpoints v m)
    (edges : N.CrossingEdge cell ↪ Fin v.cableCount) (del : Fin rows.length ≃ Fin v.deliveryCount)
    (recv : Fin rows.length → Fin a.cells), (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables v m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding)
  exact (congrArg witness same).mp ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,del,recv,atCell,matchRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedProfilePublication
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s p depth k b w d g : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w) (origin gap extent : ℕ)
    (raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    {f : BroadcastFrame} {A : AdviceLayout} {hdr : List Bool}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w}
    {trace out saved} (boot : Runs pub mac JointHeader.bootHeader bank initial trace out saved)
    (stable : f.Stable (readings out)) (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin g → Bool) ≃ Pins.Return pub mac (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pins v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (profile : (Fin g → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (profileChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (v : Fin g → Bool)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "control" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

include net ids wireFit liveWidth boot stable positive pinChoices profileChoices in
/-- Start at the chosen pin of an accepted full signed geometry profile. Its very
next two returns publish the original private slots, exact seven-word demand
rows, source pins, and the chooser's actual endpoint and receiver tables.
The clock includes startup, substitution, geometry, placement and publication. -/
theorem signed_profile_publication
    (pubEq : pub=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : control+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : f.dst=a.broadcastBase) (length : hdr.length=a.header) (fields : Pins.ProcessorFields (B).layout)
    (res : BootResidence (F:=fields) a u slot packet f A pub mac hdr initial bank v (profile v).val.2.2)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings (profile v).val.2.2))
    (gapRead : readings (profile v).val.2.2 (control+8)=gap) :
    ∃ (epoch : Returns epochPlacement pub mac (pins v).val.2.1 (pins v).val.2.2)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      traceCost trace+2+traceCost (pins v).val.1+traceCost epoch.val.1+traceCost published.val.1 ≤
        traceCost (profile v).val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings (profile v).val.2.2) ∧
      (loc).Image (readings (profile v).val.2.2) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac (profile v).val.2.1 (profile v).val.2.2,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites := by
  subst pub
  let params := core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells
  let publ := (B).bank params
  let before := (profile v).val.2.2
  have frame : (publ 0).val=a.frame := (B).frameBase_word _ fits
  have residence := res
  obtain ⟨_,_,_,_,state,retained⟩ := residence
  obtain ⟨header,pointed,shape,host⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotalWidth fresh reserve gates outputs width off ell extent (Pins.extendGuess v) installed
    ctrl widthOne two room wordRoom fits state retained
  have recordFit : task.cube.records<2^w := by
    have order := task.cube.writer_order
    omega
  obtain ⟨es,fs,r₁,r₂,mid,place,privateFit,privateImage,publish,_,paid,_,writer,keyEq⟩ :=
    signed_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
      a u slot packet other origin gap (Pins.extendGuess v) extent mac (profile v).val.2.1 fits span recordFit host rawRoom
      dt dp dl ll fieldsPos payload bounded localRoom state retained img header shape pointed gapRead ctrl teamsPos procs entries
      globalRoom wordRoom
  obtain ⟨epoch,lastRun,epochState,lastState,epSilent,dirSilent,clock⟩ :=
    chosenPin_publication f boot stable positive pins pinChoices profile profileChoices v place publish
  have tables := BootResidence.signedPublishedInputs task a u slot packet other origin task.cube.cables task.cube.cells gap dir
    dst length room span fits fields res privateImage
  have tRoom : dir.teams≤2^w := dt ▸ (fits (B).layout.teams (by simp [PacketOperands.values])).le
  have pRoom : dir.processors≤2^w := dp ▸ (fits (B).layout.processors (by simp [PacketOperands.values])).le
  have lRoom : dir.literal<2^w := dl ▸ fits (B).layout.literal (by simp [PacketOperands.values])
  have strideRoom : task.cube.cellStride≤2^w :=
    ((Nat.le_mul_of_pos_left _ cells).trans (Nat.le_add_left _ task.cube.cellBank)).trans room.le
  have startRoom : origin<2^w := by dsimp only [controlsBase,bases] at ctrl; omega
  have labels := FiniteDiagonal.slotted_label_placement task.cube dir N cell aux siteID edgeID portID F x net ids wireFit
    hk hw cells original live liveWidth publ a.next origin gap before mid writer img
    (frame ▸ privateImage) (frame ▸ privateFit) (frame ▸ header) span startRoom tRoom pRoom (two.trans widthOne)
    lRoom cellsFit strideRoom
  let physicalLabels (head : ℕ) : Prop :=
    let placed := privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let rows := dir.directory (Directory.ISA.placement (readings mid) placed.raw)
      (Directory.ISA.placement (readings mid) (tabs).livePairs)
    let data := readings (Directory.ISA.publish mid head a.next rows)
    let lab := LabelIndex.layout head data
    ∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab data) (edges : N.CrossingEdge cell ↪ Fin lab.cableCount)
      (del : Fin rows.length ≃ Fin lab.deliveryCount) (recv : Fin rows.length → Fin task.cube.cells),
      (∀ i,(recv i).val=rows[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => rows[i.val].width))
        (fromTables lab data ep) (finCongr count.symm) (edges.sumMap del.toEmbedding)
  have actual : physicalLabels (publ 0).val := labels
  have labelled : physicalLabels a.frame := (congrArg physicalLabels frame).mp actual
  have midEq : epoch.val.2.2=mid := congrArg Prod.snd epochState
  have finalEq := congrArg (fun p => p.2.2) lastState
  refine ⟨epoch,lastRun,mid,_,midEq,finalEq,epSilent,dirSilent,?_,?_⟩
  · rw [clock]
    rw [Transmission.cost_append] at paid
    omega
  · exact ⟨rfl,privateFit,privateImage,tables.1,tables.2.1,tables.2.2.1,tables.2.2.2,⟨writer,keyEq⟩,labelled,
      ⟨⟨(es++fs,r₂,_),place.seq publish⟩,(congrArg Prod.snd lastState).symm,paid⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalBootedProfilePublication
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "controlBase" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)

set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

section Physical

variable {R r t link inner n : ℕ} {Edge : Type} {gen : Fragment CellMacro.Generator.IO}
    {G : Wiring R r t d link inner n Edge} {pubs : Fin (R+1) → Arg → Word w}
    {registers : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {wire : Exterior R r link → Bool} {teamID : Fin (R+1)}
    (run : BootedPinStart gen G pubs registers args pin wire teamID)
local notation3 (prettyPrint := false) "mac₀" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "lib" => install gen n mac₀
local notation3 (prettyPrint := false) "L₀" => G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "f₀" => G.transferFrame teamID (args teamID).header (args teamID).dst
local notation3 (prettyPrint := false) "F₀" => G.processorFields teamID pin wire (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F₀ w
local notation3 (prettyPrint := false) "pubs₀" => pubs teamID
local notation3 (prettyPrint := false) "bank₀" => registers teamID
variable {s k b depth : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (extent raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    (A : AdviceLayout) (guess : Fin (G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase).guessWidth → Bool)
include net ids wireFit liveWidth in
/-- The concrete boot dictionary authenticates the pin of the geometry
run. All 28 emitted signed controls are available on that same memory. -/
theorem booted_profile_publication {o time : ℕ} {words : Fin o → ℕ}
    (paths : ProfilePaths (withStartup pinGeometry) (L₀).guessWidth pubs₀ lib bank₀ initial True time origin words
      (BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀))
    (images : ∀ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2) ∧
        ∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val)
    (pubEq : pubs₀=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : controlBase+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : (f₀).dst=a.broadcastBase) (length : hdr.length=a.header) (gap₀ : task.controls 8=gap) :
    ∃ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤time ∧
      BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀ guess ret.val.2.2 ∧
      (∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val) ∧
      PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ hdr fields pubs₀ lib
        guess (run.pins guess).val.2.1 (run.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
        (run.used+traceCost (run.pins guess).val.1) (traceCost ret.val.1) := by
  obtain ⟨profile,eff⟩ := paths.outputs trivial
  let ret := profile guess
  have read := paths.memory ret guess (eff guess).1
  obtain ⟨img,controls⟩ := images ret
  have gapRead := (controls ⟨8,by decide⟩).trans gap₀
  have boot := run.boot
  rw [siteLibrary_installed gen n] at boot
  refine ⟨ret,(eff guess).1,(eff guess).2.1,read,controls,?_⟩
  exact signed_profile_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    a u slot packet other old origin gap extent raw team subtotalWidth fresh reserve gates outputs width off ell
    boot run.stable run.positive run.pins (fun v => (run.outputs v).1) profile (fun v => (eff v).1) guess
    pubEq installed fits room widthOne hk hw cells cellsFit span rawRoom dt dp dl ll fieldsPos two teamsPos procs
    entries payload bounded localRoom globalRoom ctrl wordRoom dst length fields read img gapRead

end Physical
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.booted_profile_publication := @OAI.Computability.BorderVNP.PackedHistoryCircuit.booted_profile_publication

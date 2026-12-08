-- Prove2me | solution 1 for OAI.Computability.BorderVNP.PackedHistoryCircuit.profile_paths_table
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:07:30.14875+00:00
-- url     : https://prove2.me/submissions/a735c482-643d-46d3-b924-0b4b17be997b

import Mathlib
import Definitions.hex_3f.hex_f1.Def_BorderCalendar433D01
import Definitions.hex_1e.hex_40.Def_BorderCalendar433D02
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_13.hex_0a.Def_BorderPacket433D01
import Definitions.hex_50.hex_33.Def_BorderPacket433D02
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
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
-- OAI.Computability.VPVNP.RAMRecordIndex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMSort

variable {α : Type*}

/-- Look up a slot in the flattened array by its group index and within-group offset. -/
theorem getElem?_flatten_rect {rows : List (List α)} {W : ℕ}
    (hw : ∀ r ∈ rows, r.length = W) {v j : ℕ} (hv : v < rows.length) (hj : j < W) :
    rows.flatten[v * W + j]? = rows[v][j]? := by
  induction rows generalizing v with
  | nil => simp at hv
  | cons r rows ih =>
    have hr : r.length = W := hw r (by simp)
    cases v with
    | zero =>
      simpa only [List.flatten_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero] using
        (List.getElem?_append_left (l₁ := r) (l₂ := rows.flatten) (i := j) (hr ▸ hj))
    | succ v =>
      have hv' : v < rows.length := by simpa using hv
      simp only [List.flatten_cons, List.getElem_cons_succ, Nat.succ_mul]
      rw [List.getElem?_append_right (by omega), hr]
      rw [show v * W + W + j - W = v * W + j by omega]
      exact ih (fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)) hv'

end RAMSort

end VPVNP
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

-- OAI.Computability.BorderVNP.DiagonalTallyBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits
open scoped Fin.CommRing

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)

/-- Untouched registers are preserved across a sequence of instructions. -/
theorem Preserves.trans {w : ℕ} {d : List Reg} {s t z : Bank w}
    (h : Preserves d s t) (h' : Preserves d t z) : Preserves d s z :=
  fun i hi => (h' i hi).trans (h i hi)

private theorem word_eq {w a : ℕ} (x : Word w) (h : x.val = a) : x = word w a := by
  rw [← h]
  exact Fin.ext (word_val w _ x.isLt).symm

/-- One legal bit consumes seven native ticks. Arithmetic takes place in words,
so the last doubling may wrap without altering the accumulated result. -/
theorem bitBody_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (hone : (s 63).val = 1)
    (hb : (m (s 50).val).val = b.toNat) :
    ∃ es t, Runs pub mac bitBody s m es t m ∧ TraceOK es [] 7 ∧ Preserves digitScratch s t ∧
      t 50 = s 50+1 ∧ t 55 = s 55+1 ∧ t 56 = s 56 + word w b.toNat * s 57 ∧ t 57 = s 57+s 57 := by
  let u := Function.update s (59 : Reg) (m (s 50).val)
  let e := effect false u m digitUpdate
  have h63 : s 63 = 1 := word_eq _ hone
  have h59 : m (s 50).val = word w b.toNat := word_eq _ hb
  have hle : ¬ u 63 < u 59 := by
    change ¬ (u 63).val < (u 59).val
    cases b <;> simp [u, hone, hb]
  have update := effect_runs pub mac false u m digitUpdate (by decide)
  have hm : e.mem = m := rfl
  change Runs pub mac digitUpdate u m e.trace e.bank e.mem at update
  rw [hm] at update
  have step := Runs.seq (Runs.load pub mac 59 50 s m)
    (Runs.ifLt (a := .reject) (x := 63) (y := 59) (b := digitUpdate)
      (s := u) (by simpa only [ite_eq_right hle] using update))
  refine ⟨_,e.bank,step,?_,?_,?_⟩
  · simp [e, digitUpdate, Code.block, effect, TraceOK, tick]
  · intro i hi
    simp only [digitScratch,List.mem_cons,not_or] at hi
    simp [e,digitUpdate,Code.block,effect,u,Function.update,hi]
  · simp [e,digitUpdate,Code.block,effect,u,Function.update,BinaryOp.eval,h63,h59]

/-- The digit loop at an arbitrary current position adds the natural value of the
remaining little-endian bits times the current place. It performs no writes. -/
theorem bitLoop_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p j width : ℕ}
    (hp : (s 50).val = p) (hj : (s 55).val = j) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : j+bs.length = width) (hfit : p+bs.length < 2^w) (hbits : BitsAt m p bs) :
    ∃ es t, Runs pub mac (.whileLt 55 52 bitBody) s m es t m ∧ TraceOK es [] (8*bs.length+1) ∧
      Preserves digitScratch s t ∧ (t 50).val = p+bs.length ∧
      t 56 = s 56 + s 57 * word w (VPVNP.TapeWord.value bs) := by
  induction bs generalizing s p j with
  | nil =>
    have heq : s 55 = s 52 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,?_⟩
    · simp [TraceOK,tick]
    · simp [VPVNP.TapeWord.value]
  | cons b bs ih =>
    obtain ⟨hb,hrest⟩ := hbits
    obtain ⟨es,t,run,htrace,hpres,hp',hj',ha',hv'⟩ := bitBody_runs pub mac s m b hone (hp ▸ hb)
    have hval1 : (1 : Word w).val = 1 := by
      rw [← show s 63 = 1 from word_eq _ hone,hone]
    have hp'' : (t 50).val = p+1 := by
      rw [hp', Fin.val_add_eq_of_add_lt (by simp only [hp,hval1]; simp at hfit; omega), hp,hval1]
    have hj'' : (t 55).val = j+1 := by
      have hbound : width < 2^w := hw ▸ (s 52).isLt
      rw [hj', Fin.val_add_eq_of_add_lt (by simp only [hj,hval1]; simp at hlen; omega),hj,hval1]
    have hguard : s 55 < s 52 := by
      change (s 55).val < (s 52).val
      simp only [List.length_cons] at hlen
      omega
    obtain ⟨fs,z,next,hft,hpZ,hptr,hacc⟩ := ih t hp'' hj'' ((congrArg Fin.val (hpres 52 (by decide))).trans hw)
      ((congrArg Fin.val (hpres 63 (by decide))).trans hone) (by simp at hlen; omega)
      (by simp at hfit; omega) hrest
    refine ⟨_,z,.whileStep hguard run next,?_, hpres.trans hpZ, ?_, ?_⟩
    · have he : 7+(8*bs.length+1)+1 = 8*(b::bs).length+1 := by simp; omega
      simpa only [he, List.nil_append] using (htrace.append hft).cons_tick
    · simp only [List.length_cons]; omega
    · rw [hacc,ha',hv']
      rw [VPVNP.TapeWord.value, DiagonalResidueRAM.word_add,
        show word w (2 * VPVNP.TapeWord.value bs) = word w 2 * word w (VPVNP.TapeWord.value bs) from Fin.ext (Nat.mul_mod ..),
        DiagonalResidueRAM.word_two]
      ring

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK effect effect_runs)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

private theorem bits_congr (m m' : Memory w) (p : ℕ) (bs : List Bool) (hb : BitsAt m p bs)
    (he : ∀ j, p ≤ j → j < p+bs.length → m' j = m j) : BitsAt m' p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have h := he p le_rfl (by simp)
    refine ⟨h ▸ hb.1, ih _ hb.2 (fun j hj hn => he j (by omega) ?_)⟩
    simp at *; omega

/-- The encoded words can be read from any memory agreeing throughout the raw bit interval. -/
theorem words_congr (m m' : Memory w) (p width : ℕ) (xs : List (List Bool))
    (hx : WordsAt m p xs) (hw : ∀ b ∈ xs, b.length = width)
    (he : ∀ j, p ≤ j → j < p+xs.length*width → m' j = m j) : WordsAt m' p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b xs ih =>
    have h := hw b List.mem_cons_self
    have he' : ∀ j, p ≤ j → j < p+width+xs.length*width → m' j = m j := by
      simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using he
    refine ⟨bits_congr _ _ _ _ hx.1 (fun j hj hh => he' j hj (by omega)),
      ih (p+b.length) hx.2 (fun l hl => hw _ (.tail _ hl)) ?_⟩
    intro j hj hn; exact he' j (by omega) (by omega)

/-- A complete word consumes three setup instructions, eight instructions per
bit including its loop test, a terminal bit-loop test, and three write instructions. -/
theorem wordBody_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bs : List Bool) {p d i : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hw : (s 52).val = bs.length) (hone : (s 63).val = 1)
    (hfit : p+bs.length < 2^w) (hdfit : d+1 < 2^w) (hifit : i+1 < 2^w)
    (hb : BitsAt m p bs) :
    ∃ es t, Runs pub mac wordBody s m es t (Function.update m d (word w (value bs))) ∧
      TraceOK es [] (8*bs.length+7) ∧ Preserves scratch s t ∧
      (t 50).val = p+bs.length ∧ (t 53).val = d+1 ∧ (t 54).val = i+1 := by
  let a := effect false s m startWord
  have ha := effect_runs pub mac false s m startWord (by decide)
  change Runs pub mac startWord s m a.trace a.bank m at ha
  have a50 : (a.bank 50).val = p := by simpa [a,startWord,effect,Code.block,Function.update] using hp
  have a55 : (a.bank 55).val = 0 := by simp [a,startWord,effect,Code.block,Function.update]
  have a52 : (a.bank 52).val = 0+bs.length := by simpa [a,startWord,effect,Code.block,Function.update] using hw
  have a63 : (a.bank 63).val = 1 := by simpa [a,startWord,effect,Code.block,Function.update] using hone
  obtain ⟨fs,y,loop,ht,hy,hy50,hy56⟩ := bitLoop_runs pub mac a.bank m bs a50 a55 a52 a63 rfl hfit hb
  have h1 : s 63 = 1 := Fin.ext (by rw [hone, ← DiagonalResidueRAM.word_one]; exact
    (word_val w 1 (hone ▸ (s 63).isLt)).symm)
  have hyacc : y 56 = word w (value bs) := by
    simpa [a,startWord,Code.block,effect,Function.update,h1] using hy56
  have y53 : (y 53).val = d := by
    rw [hy 53 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hd
  have y54 : (y 54).val = i := by
    rw [hy 54 (by decide)]
    simpa [a,startWord,Code.block,effect,Function.update] using hi
  have y63 : (y 63).val = 1 := (congrArg Fin.val (hy 63 (by decide))).trans a63
  let e := effect false y m finishWord
  have run := effect_runs pub mac false y m finishWord (by decide)
  change Runs pub mac finishWord y m e.trace e.bank e.mem at run
  have hem : e.mem = Function.update m d (word w (value bs)) := by
    simp [e,finishWord,Code.block,effect,y53,hyacc]
  rw [hem] at run
  refine ⟨_,e.bank,.seq ha (.seq loop run),?_,?_,?_,?_,?_⟩
  · have hta : TraceOK a.trace [] 3 := by simp [a,startWord,Code.block,effect,TraceOK,tick]
    have hte : TraceOK e.trace [] 3 := by simp [e,finishWord,Code.block,effect,TraceOK,tick]
    have he : 3 + (8*bs.length+1+3) = 8*bs.length+7 := by omega
    simpa only [List.nil_append, he] using hta.append (ht.append hte)
  · intro j hj
    have hd' : j ∉ digitScratch := fun h => hj (by simpa [scratch,digitScratch] using
      (show j = 50 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ j = 56 ∨ j = 57 ∨ j = 59 ∨ j = 60 ∨ j = 61 from by
        simp [digitScratch] at h; tauto))
    have h₁ := hy j hd'
    simp [scratch] at hj
    simpa [e,finishWord,Code.block,effect,a,startWord,Function.update,hj] using h₁
  · simpa [e,finishWord,Code.block,effect,Function.update] using hy50
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 53).val+(y 63).val < 2^w by omega),y53,y63]
  · simp only [e,finishWord,Code.block,effect,BinaryOp.eval]
    simp [Function.update,Fin.val_add_eq_of_add_lt (show (y 54).val+(y 63).val < 2^w by omega),y54,y63]

/-- All words are packed in sequence, on disjoint bounded input and output intervals.
The destination stores coincide with the mathematical little-endian interpretation. -/
theorem wordsLoop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (xs : List (List Bool)) {p d i width total : ℕ}
    (hp : (s 50).val = p) (hd : (s 53).val = d) (hi : (s 54).val = i)
    (hc : (s 51).val = total) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hlen : i+xs.length = total) (hwidth : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac (.whileLt 54 51 wordBody) s m es t (outputMemory m d xs) ∧
      TraceOK es [] (xs.length*(8*width+8)+1) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  induction xs generalizing s m p d i with
  | nil =>
    have heq : s 54 = s 51 := Fin.ext (by simp_all)
    refine ⟨_,s,.whileDone (by simp [heq]),?_,(fun _ _ => rfl),by simpa using hp,by simpa using hd⟩
    simp [TraceOK,tick]
  | cons b xs ih =>
    obtain ⟨hbits,hrest⟩ := hb
    have hbwidth := hwidth b List.mem_cons_self
    have hn := fun l (h : l ∈ xs) => hwidth l (.tail b h)
    simp only [List.length_cons, Nat.succ_mul] at hlen hfit hdfit hsep
    have htotal : total < 2^w := hc ▸ (s 51).isLt
    have guard : s 54 < s 51 := by change (s 54).val < (s 51).val; omega
    obtain ⟨es,t,run,htrace,hp',ht50,ht53,ht54⟩ := wordBody_runs pub mac s m b hp hd hi
      (hw.trans hbwidth.symm) hone (by omega) (by omega) (by omega) hbits
    let m' := Function.update m d (word w (value b))
    have hr : WordsAt m' (p+b.length) xs :=
      words_congr m m' _ width xs hrest hn (fun j hj hj' => by
        have : j ≠ d := by omega
        simp [m',this])
    obtain ⟨fs,z,loop,hft,hpr,hz50,hz53⟩ := ih t m' ht50 ht53 ht54
      ((congrArg Fin.val (hp' 51 (by decide))).trans hc) ((congrArg Fin.val (hp' 52 (by decide))).trans hw)
      ((congrArg Fin.val (hp' 63 (by decide))).trans hone) (by omega) hn (by omega) (by omega)
      (by omega) hr
    refine ⟨_,z,.whileStep guard run loop,?_,hp'.trans hpr,by simp only [List.length_cons, Nat.succ_mul]; omega,by simp only [List.length_cons]; omega⟩
    have he : 8*b.length+7+(xs.length*(8*width+8)+1)+1 = (b::xs).length*(8*width+8)+1 := by rw [List.length_cons,Nat.succ_mul xs.length (8*width+8)]; omega
    simpa only [he, List.nil_append] using (htrace.append hft).cons_tick

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (TraceOK effect effect_runs)

/-- The physical width test accepts every fitting width, preserving every register
other than the two scratch values used for the high-bit calculation. -/
theorem widthGuard_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hone : (s 63).val = 1) (hfit : (s 52).val ≤ w) :
    ∃ es t, Runs pub mac widthGuard s m es t m ∧ TraceOK es [] (widthTicks (s 52).val) ∧
      Preserves [60,61] s t := by
  let a := Function.update s (60 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 60 0) s m [tick w] a m := Runs.localStep _ rfl rfl
  by_cases hz : (s 52).val = 0
  · have eq : a 52 = a 60 := by apply Fin.ext; simp [a,hz]
    have tail : Runs pub mac (.ifEq 52 60 .nop (.seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61)
      (.ifEq 61 60 .reject .nop)))) a m [tick w,tick w] a m :=
      .ifEq (by rw [ite_eq_left eq]; exact Runs.localStep _ rfl rfl)
    refine ⟨_,a,.seq init tail,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [a,hj]
  · have neq : a 52 ≠ a 60 := fun he => hz (by simpa [a] using congrArg Fin.val he)
    let y := Function.update a (61 : Reg) (a 52-a 63)
    let z := Function.update y (61 : Reg) (BinaryOp.shiftLeft.eval (y 63) (y 61))
    have sub : Runs pub mac (.binary .sub 61 52 63) a m [tick w] y m := Runs.localStep _ rfl rfl
    have shift : Runs pub mac (.binary .shiftLeft 61 63 61) y m [tick w] z m := Runs.localStep _ rfl rfl
    have hle : s 63 ≤ s 52 := by change (s 63).val ≤ (s 52).val; omega
    have sy : (y 61).val = (s 52).val-1 := by simp [y,a,Fin.sub_val_of_le hle,hone]
    have sy63 : (y 63).val = 1 := by simpa [y,a,Function.update] using hone
    have hk : (s 52).val-1 < w := by omega
    have hpow : 2 ^ ((s 52).val-1) < 2^w := Nat.pow_lt_pow_right Nat.one_lt_two hk
    have high : (z 61).val = 2 ^ ((s 52).val-1) := by
      simp [z,BinaryOp.eval,sy,sy63,hk,Nat.shiftLeft_eq,Nat.mod_eq_of_lt hpow]
    have zero : (z 60).val = 0 := by simp [z,y,a,Function.update]
    have test : z 61 ≠ z 60 := fun he => by rw [he,zero] at high; exact (Nat.ne_of_gt (Nat.two_pow_pos _)) high.symm
    have yes : Runs pub mac (.ifEq 61 60 .reject .nop) z m [tick w,tick w] z m :=
      .ifEq (by rw [ite_eq_right test]; exact Runs.localStep _ rfl rfl)
    have main := Runs.ifEq (s := a) (x := 52) (y := 60) (a := .nop)
      (b := .seq (.binary .sub 61 52 63) (.seq (.binary .shiftLeft 61 63 61) (.ifEq 61 60 .reject .nop)))
      (by simpa only [ite_eq_right neq] using Runs.seq sub (Runs.seq shift yes))
    refine ⟨_,z,.seq init main,?_,?_⟩
    · simp [TraceOK,tick,widthTicks,hz]
    · intro j hj
      simp at hj
      simp [z,y,a,Function.update,hj]

end DiagonalTallyBits

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMGather
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

variable {w : ℕ}

/-- Natural multiplication agrees with the machine's modular multiplication. -/
theorem word_mul (w i j : ℕ) : word w (i*j) = word w i * word w j := Fin.ext (Nat.mul_mod ..)

/-- A write outside the source and gather-list intervals preserves the input table. -/
theorem sourcesAt_update (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool)) (a : ℕ) (b : Word w)
    (h : sourcesAt m ip xs) (he : a < ip) (hs : ∀ t ∈ xs, t.1 ≠ a) :
    sourcesAt (Function.update m a b) ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨addr,bit⟩ := x
    obtain ⟨hh,hf,hb,ht⟩ := h
    have other := hs (addr,bit) (by simp)
    exact ⟨(Function.update_of_ne (by omega : ip ≠ a) ..).trans hh,hf,
      (Function.update_of_ne other ..).trans hb,ih _ ht (by omega) (fun t h => hs _ (by simp [h]))⟩

/-- Word effects of the gather initializer, including the actual two stores. -/
theorem gather_setup_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.loaded s)
    (hb : d.base+1 < 2^w) :
    let e := effect false s m gatherSetup
    d.stable e.bank ∧ e.bank 40 = word w (d.base+2) ∧ e.bank 41 = 0 ∧
      e.bank 42 = word w (d.advice+3*d.gates) ∧ e.mem = setConstants m d.base ∧
      TraceOK e.trace [] 11 := by
  rcases hs with ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have add1 (a : ℕ) : word w a + 1 = word w (a+1) := (word_add w a 1).symm
  have mul3 (a : ℕ) : word w a * Fin.ofNat (2^w) 3 = word w (3*a) := by
    rw [Nat.mul_comm,word_mul]; rfl
  simp only [gatherSetup,Code.block,effect]
  simp [Frame.stable,Frame.loaded,Function.update, BinaryOp.eval, TraceOK,tick,setConstants,
    h₀,h₁,h₂,h₃,h₄,h₅,-word_add,word_val _ _ (show d.base<2^w by omega)]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change word w d.base + 1 + 1 = word w (d.base+2)
    rw [add1,add1]
  · rw [word_add,← mul3]
    rfl
  · change Function.update (Function.update m d.base 0) (word w d.base + 1).val 1 =
      Function.update (Function.update m d.base 0) (d.base+1) 1
    rw [add1,word_val _ _ hb]

/-- A complete indirect fetch, write and cursor advance takes six ticks and
leaves the six header operands and the two fixed constants unchanged. -/
theorem gather_body_effect (d : Frame) (s : Bank w) (m : Memory w) (hs : d.stable s)
    (start ip i a : ℕ) (b : Bool) (hstart : s 40 = word w start) (hi : s 41 = word w i)
    (hip : s 42 = word w ip) (hword : m ip = word w a) (hbit : m a = wordBit w b)
    (hsfit : start < 2^w) (hifit : ip < 2^w) (hafit : a < 2^w) :
    let e := effect false s m gatherBody
    d.stable e.bank ∧ e.bank 40 = word w (start+1) ∧ e.bank 41 = word w (i+1) ∧
      e.bank 42 = word w (ip+1) ∧ e.mem = Function.update m start (wordBit w b) ∧ TraceOK e.trace [] 6 := by
  rcases hs with ⟨⟨h₀,h₁,h₂,h₃,h₄,h₅⟩,h₆,h₇⟩
  simp [gatherBody,Code.block,effect,Frame.stable,Frame.loaded,Function.update,BinaryOp.eval,TraceOK,tick,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hstart,hi,hip,word_val _ _ hsfit,word_val _ _ hifit,word_val _ _ hafit,
    hword,hbit]

/-- Scan all query bits on true memory, maintaining the source addresses and
their values while earlier output words are written. -/
theorem gather_loop (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (d : Frame)
    (s : Bank w) (m : Memory w) (start ip i : ℕ) (xs : List (ℕ × Bool))
    (hs : d.stable s) (hstart : s 40 = word w start) (hi : s 41 = word w i) (hip : s 42 = word w ip)
    (hn : i+xs.length = d.query) (hq : d.query < 2^w) (hsrc : sourcesAt m ip xs)
    (hsep : start + xs.length ≤ ip) (hipFit : ip + xs.length < 2^w)
    (hdis : ∀ t ∈ xs, t.1 < start ∨ start+xs.length ≤ t.1) :
    ∃ t, Exact pub mac (.whileLt 41 37 gatherBody) s m [] (7*xs.length+1) t
      (putBits m start (xs.map Prod.snd)) ∧ d.stable t := by
  induction xs generalizing s m start ip i with
  | nil =>
    have he : i=d.query := by simpa using hn
    exact ⟨s,⟨[tick w],.whileDone (by simp [hi,hs.1.2.2.2.2.2,he]),by simp [TraceOK,tick]⟩,hs⟩
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have hit : i<d.query := by simp at hn; omega
    have guard : s 41 < s 37 := by
      change (s 41).val < (s 37).val
      rw [hi,hs.1.2.2.2.2.2,word_val _ _ (hit.trans hq),word_val _ _ hq]; exact hit
    obtain ⟨ha,haf,hb,ht⟩ := hsrc
    let e := effect false s m gatherBody
    obtain ⟨hst,hst',hi',hip',hm',he⟩ := gather_body_effect d s m hs start ip i a b hstart hi hip
      ha hb (by simp at hsep hipFit; omega) (by simp at hipFit; omega) haf
    have hnext : sourcesAt e.mem (ip+1) xs := by
      rw [show e.mem = _ from hm']
      apply sourcesAt_update _ _ _ _ _ ht (by simp at hsep; omega)
      intro t ht
      have hd := hdis t (by simp [ht])
      simp only [List.length_cons] at hd; omega
    obtain ⟨t,⟨es,hr,tr⟩,hz⟩ := ih e.bank e.mem (start+1) (ip+1) (i+1) hst hst' hi' hip'
      (by simp at hn; omega) hnext (by simp at hsep; omega) (by simp at hipFit; omega)
      (fun t ht => by have hh := hdis t (by simp [ht]); simp only [List.length_cons] at hh; omega)
    have step := Runs.whileStep guard (effect_runs pub mac false s m gatherBody (by decide)) hr
    have tr' := (he.append tr).cons_tick
    refine ⟨t,⟨tick w :: (e.trace++es),?_,?_⟩,hz⟩
    · simpa only [List.map_cons,putBits,← hm'] using step
    · rw [show 7*((a,b)::xs).length+1 = 6+(7*xs.length+1)+1 by simp; omega]
      exact tr'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Preservation of the twelve persistent registers preserves the invariant. -/
theorem Ready.congr {w : ℕ} {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (agree : ∀ i : Reg, i.val < 12 → readings t i = readings s i) : Ready L x t :=
  ⟨(agree 0 (by decide)).trans h.team, (agree 1 (by decide)).trans h.one,
   (agree 2 (by decide)).trans h.zero, (agree 3 (by decide)).trans h.literal,
   (agree 4 (by decide)).trans h.stride, (agree 5 (by decide)).trans h.offset,
   (agree 6 (by decide)).trans h.cursor, (agree 7 (by decide)).trans h.count,
   (agree 8 (by decide)).trans h.width, (agree 9 (by decide)).trans h.ibase,
   (agree 10 (by decide)).trans h.hbase, (agree 11 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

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

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Pin setup loads the frame and computes every persistent register without wrapping. -/
theorem pinSetup_run {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (h : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) :
    ∃ es t, Runs pub macros pinSetup s m es t m ∧ traceCost es ≤ pinSetup.slots ∧ Ready L 0 t := by
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hframe
  have safe : pinSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [pinSetup, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, h.teams, h.link, h.literal,
      h.processors]
    unfold Layout.stride Layout.offset at hs
    unfold Layout.count at hc
    omega
  obtain ⟨es, t, run, cost, agree⟩ := pinSetup.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, ?_⟩
  constructor <;>
    simp (config := { decide := true }) [agree, pinSetup, Code.block, readFrameFixed, Code.evalNat,
      addressOp, h.team, h.teams, h.processors, h.literal, h.link, h.width, h.ibase, h.hbase,
      h.starbase, Layout.offset, Layout.stride, Layout.count]

/-- The processor stride and pin-field offset give the physical address used by the reader. -/
theorem livePinAddress_layout (L : Layout) (x : ℕ) :
    livePinAddress L.teams L.literal L.link x =
      x / L.literal * L.stride + L.offset + x % L.literal := by
  unfold livePinAddress Layout.stride Layout.offset
  rw [show 2 * L.literal + (L.teams-1)*L.link =
    L.literal + (L.teams-1)*L.link + L.literal by omega]

/-- Reading a secondary pin returns the word at its physical address and preserves the cursor. -/
theorem fetchLivePin_run {w : ℕ} (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w) :
    ∃ es t, Runs pub macros fetchLivePin s m es t m ∧ traceCost es ≤ fetchLivePin.slots ∧
      Ready L x t ∧ readings t 14 = readings m (livePinAddress L.teams L.literal L.link x) := by
  rw [livePinAddress_layout] at ha ⊢
  have safe : fetchLivePin.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [fetchLivePin, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOp, addressOpFits, h.cursor, h.literal, h.stride, h.offset, hl]
    omega
  obtain ⟨es, t, run, cost, agree⟩ := fetchLivePin.runReadOnly pub macros m s safe
  refine ⟨es, t, run, cost, h.congr (fun i hi ↦ ?_), ?_⟩
  · rw [agree]
    exact fetchLivePin.evalNat_protected _ _ _ (by decide : fetchLivePin.protects 12 = true) i hi
  · simp (config := { decide := true }) [agree, fetchLivePin, Code.block, Code.evalNat, addressOp,
      h.cursor, h.literal, h.stride, h.offset]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsEffects
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Deterministic native fragments have empty choice strings. -/
theorem noChoices {c s m es t mt} (r : Runs pub macros c s m es t mt)
    (h : c.deterministic = true) : es.flatMap TeamRAM.Event.choices = [] := by
  induction r with
  | atom _ _ hs => simp [OAI.Computability.BorderVNP.RoutingISA.deterministic_atom_bits h hs]
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [a ha, b hb]
  | ifEq _ ih | ifLt _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp [tick, ih (by split <;> assumption)]
  | choose => contradiction
  | whileDone => rfl
  | whileStep _ _ _ a b => simp [tick, a h, b h]

/-- The real branch writes the physical input word to the live-column array and makes
exactly one private guess, recording it in register 15. -/
theorem realTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) :
    ∃ es t, Runs pub macros realTail s m es t (Function.update m (s 10+s 6).val (s 14)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ SamePrefix s t ∧
      t 15 = (if b then s 1 else s 2) := by
  let z := effect b s m realTail
  have rr := effect_runs pub macros b s m realTail (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, realTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    have h15 : i ≠ 15 := by intro e; subst i; omega
    cases b <;> simp [z, realTail, Code.block, effect, h16, h15]
  · cases b <;> simp [z, realTail, Code.block, effect, Function.update]

/-- The common suffix changes exactly the designated scratch entry and the cursor in the
persistent register prefix. The increment is the native word addition. -/
theorem stepTail_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros stepTail s m es t (Function.update m (s 9+s 6).val (s 15)) ∧
      traceCost es = 3 ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      SamePrefix (Function.update s 6 (s 6+s 1)) t := by
  let z := effect false s m stepTail
  have rr := effect_runs pub macros false s m stepTail (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, stepTail, Code.block, effect, BinaryOp.eval, Function.update] using rr
  · intro i hi
    have h16 : i ≠ 16 := by intro e; subst i; omega
    by_cases he : i = 6 <;> simp [z, stepTail, Code.block, effect, BinaryOp.eval, he, h16]

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsPositive
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem positive_atom {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t : Bank w} {c : Code} {sgn : TeamRAM.Sign} {bs : List Bool} {old : List (Word w)}
    (hn : c.positive = true) (hc : c.isAtom = true)
    (ha : (c.atom pub macros s).advance bs old = some (t,sgn)) : sgn = .plus := by
  cases c <;> simp only [Code.positive, Code.isAtom, Bool.false_eq_true] at hc hn <;> try contradiction
  all_goals simp only [Code.atom] at ha
  case' binary => split at ha
  case' sign b => cases b <;> simp only [Code.positive, Bool.false_eq_true] at hn
  all_goals
    cases bs <;> cases old with
    | nil => simp_all [TeamRAM.Instr.advance]
    | cons a «as» => cases «as» <;> simp_all [TeamRAM.Instr.advance]

/-- Every recorded event of positive assembly contributes the multiplicative unit to its path weight. -/
theorem Runs.positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt c} (r : Runs pub macros c s m es t mt) (hn : c.positive = true) :
    ∀ e ∈ es, e.sign = .plus := by
  induction r with
  | atom hc _ ha => simpa using positive_atom hn hc ha
  | seq _ _ a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    exact fun e he => (List.mem_append.mp he).elim (a ha e) (b hb e)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hn
    have h := ih (by split <;> assumption)
    simp_all [tick, choiceTick]
  | whileDone => simp [tick]
  | whileStep _ _ _ a b =>
    have h := a hn
    have j := b hn
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact (List.mem_append.mp he).elim (h e) (j e)

namespace Pins

/-- All chronological events in the preparation branch have positive sign. The fresh
guess for each index bit contributes unit weight. -/
theorem preparePins_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (r : Runs pub macros preparePins s m es t mt) : ∀ e ∈ es, e.sign = .plus :=
  r.positive (by decide)

end Pins

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- Read a rectangular array of processor rows at its row-major address. -/
theorem getElem?_rows {α : Type*} {N W : ℕ} (f : Fin N → List α)
    (hw : ∀ i, (f i).length = W) (i : Fin N) (j : ℕ) (hj : j < W) :
    (List.ofFn f).flatten[i.val * W + j]? = (f i)[j]? := by
  apply (RAMSort.getElem?_flatten_rect (rows := List.ofFn f) (W := W) ?_
    (by simp : i.val < (List.ofFn f).length) hj).trans
  · simp only [List.getElem_ofFn, Fin.eta]
  · intro a ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
    exact hw k

/-- A literal lookup reads the original program-prefix or free literal bit at its offset. -/
theorem header_literal (i : Fin L.processors) (j : Fin L.literal) :
    r.header[i.val*L.stride+j.val]? = (r.literal i)[j.val]? := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  rw [header, getElem?_rows r.row r.row_length i j hj]
  unfold row TeamTapeInput.inputData
  have lit : j.val < (r.literal i).length := by rw [r.literal_length]; exact j.isLt
  rw [List.append_assoc, List.getElem?_append_left lit]

/-- A preserved literal probe returns the original bit of that processor's literal. -/
theorem ContainsInput.literal {w : ℕ} {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (i : Fin L.processors) (j : Fin L.literal) :
    m (i.val*L.stride+j.val) = TeamTapeInputEmit.headerWord w (r.literal i) j.val := by
  have hj : j.val < L.stride := by unfold Layout.stride; omega
  have ha : i.val * L.stride + j.val < r.header.length := by
    rw [r.header_length]
    exact (Nat.add_lt_add_left hj _).trans_le ((Nat.succ_mul _ _).symm ▸
      Nat.mul_le_mul_right L.stride i.isLt)
  rw [h _ ha]
  simp only [TeamTapeInputEmit.headerWord, r.header_literal]

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallyBitsPack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyBits

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val TraceOK)
open VPVNP.TapeWord (value value_lt)

variable {w : ℕ}

/-- Outside the destination interval the final memory agrees with its input. -/
theorem outputMemory_outside (m : Memory w) (d a : ℕ) (xs : List (List Bool))
    (h : a < d ∨ d+xs.length ≤ a) : outputMemory m d xs a = m a := by
  induction xs generalizing d m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at h
    rw [outputMemory, ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- The output word at each coordinate is the decoded little-endian value of exactly
its own `width` bits, including when the width is zero. -/
theorem outputMemory_word (m : Memory w) (d : ℕ) (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    outputMemory m d xs (d+i) = word w (value xs[i]) := by
  induction xs generalizing m d i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp [outputMemory,outputMemory_outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    | succ i =>
      have hi' : i < bs.length := by simpa using hi
      simpa [outputMemory,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (Function.update m d (word w (value b))) (d+1) i hi'

/-- On a disjoint bounded layout and a canonical bit stream the physical instruction
table decodes every broadcast word. Registers outside the documented ABI scratch
are preserved and the event record has no private guesses or sign changes. -/
theorem pack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (xs : List (List Bool)) {p d width : ℕ} (hp : (s 50).val = p) (hd : (s 53).val = d)
    (hc : (s 51).val = xs.length) (hw : (s 52).val = width) (hone : (s 63).val = 1)
    (hwidth : width ≤ w) (hwords : ∀ b ∈ xs, b.length = width)
    (hfit : p+xs.length*width < 2^w) (hdfit : d+xs.length < 2^w)
    (hsep : p+xs.length*width ≤ d ∨ d+xs.length ≤ p) (hb : WordsAt m p xs) :
    ∃ es t, Runs pub mac pack s m es t (outputMemory m d xs) ∧
      TraceOK es [] (ticks xs.length width) ∧ Preserves scratch s t ∧
      (t 50).val = p+xs.length*width ∧ (t 53).val = d+xs.length := by
  obtain ⟨es,t,guard,ht,hp₁⟩ := widthGuard_runs pub mac s m hone (hw ▸ hwidth)
  let u := Function.update t (54 : Reg) (0 : Word w)
  have init : Runs pub mac (.constant 54 0) t m [tick w] u m := Runs.localStep _ rfl rfl
  have hu (j : Reg) (h : j ∉ [54,60,61]) : u j = s j := by
    simp at h
    simp [u,h,hp₁ j (by simp [h])]
  obtain ⟨fs,z,run,hfs,hp₂,hz,hz'⟩ := wordsLoop_runs pub mac u m xs
    ((congrArg Fin.val (hu 50 (by decide))).trans hp) ((congrArg Fin.val (hu 53 (by decide))).trans hd)
    (i := 0) (by simp [u]) ((congrArg Fin.val (hu 51 (by decide))).trans hc)
    ((congrArg Fin.val (hu 52 (by decide))).trans hw) ((congrArg Fin.val (hu 63 (by decide))).trans hone)
    (Nat.zero_add _) hwords hfit hdfit hsep hb
  refine ⟨_,z,.seq guard (.seq init run),?_,?_,hz,hz'⟩
  · have h₁ : TraceOK [tick w] [] 1 := by simp [TraceOK,tick]
    simpa [ticks,hw,Nat.add_assoc] using ht.append (h₁.append hfs)
  · intro j hj
    apply (hp₂ j hj).trans
    apply hu
    simp [scratch] at hj
    simp [hj]

end DiagonalTallyBits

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

/-- Every requested bit is in the literal of the indicated processor. -/
theorem Stripe.src_lt {a : Stripe} {f : BroadcastFrame} {w b i : ℕ} (h : a.Fits f w b)
    (hi : i < a.words*w) : a.src f.stride i < f.processors*f.stride := by
  have hp := (Nat.div_lt_iff_lt_mul h.positive).mpr (hi.trans_le h.capacity)
  have hh := Nat.mul_le_mul_right f.stride (show i/a.width+1 ≤ f.processors from hp)
  have hj := Nat.mod_lt i h.positive
  have hl := h.literal
  have hstride : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
  rw [Nat.succ_mul] at hh
  unfold src; omega

/-- Read the deinterleaved bit from its dense position. -/
theorem Stripe.image_at {a : Stripe} {stride n i : ℕ} {α : Type*} (m : ℕ → α) (hi : i<n) :
    a.image stride m n (a.dense+i) = m (a.src stride i) := by simp [image,hi]

/-- Other words survive the entire advice-copy prefix. -/
theorem Stripe.image_outside {a : Stripe} {stride n j : ℕ} {α : Type*} (m : ℕ → α)
    (h : j < a.dense ∨ a.dense+n ≤ j) : a.image stride m n j = m j := by
  simp [image, show ¬ (a.dense ≤ j ∧ j-a.dense<n) by omega]

private theorem image_succ (a : Stripe) (stride n : ℕ) {α : Type*} (m : ℕ → α) :
    Function.update (a.image stride m n) (a.dense+n) (m (a.src stride n)) = a.image stride m (n+1) := by
  funext j
  by_cases he : j = a.dense+n
  · subst j
    simp [Stripe.image]
  · rw [Function.update_of_ne he]
    unfold Stripe.image
    split_ifs <;> first | rfl | omega

private theorem read_fit {w : ℕ} (d : Reg) (field : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) : (readFrame d 62 63 field).safeReadOnly w pub mem s ↔ pub 0 + field.val < 2^w := by
  simp (config := { decide := true }) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

private theorem setup_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    (given : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    BoundedRun pub mac beginStripe s m beginStripe.slots (State a f.stride w (readings m) 0) := by
  obtain ⟨_,R,r,lit,link,_,_⟩ := frame
  obtain ⟨o,b,d,c,v⟩ := given
  have frameRoom : readings pub 0+101 < 2^w := by change (pub 0).val+101 < _; have := space.afterFrame; have := space.denseFit; omega
  have sr : 2*f.literal+(f.teams-1)*f.link < 2^w :=
    (Nat.le_mul_of_pos_left f.stride fit.procs).trans_lt (fit.input.trans_lt (pub 0).isLt)
  have hw : w ≠ 0 := by rintro rfl; simp at frameRoom
  have safe : beginStripe.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := { decide := true }) [beginStripe,Code.block,Code.safeReadOnly,Code.evalNat,
      read_fit,readFrameFixed,addressOpFits,addressOp,R,lit,link,c,v,hw]
    have := fit.three
    have := space.denseFit
    omega
  obtain ⟨es,z,run,ct,hz⟩ := beginStripe.runReadOnly pub mac m s safe
  refine ⟨es,z,m,run,ct,?_⟩
  constructor
  case mem => funext i; simp [Stripe.image,NatState.ofWords]
  all_goals
    change readings z _ = _
    rw [hz]
    simp (config := {decide := true}) [beginStripe,Code.block,Code.evalNat,readFrameFixed,addressOp,
      BroadcastFrame.stride,R,lit,link,o,b,d,c,v,Nat.mul_comm]

private theorem copy_run {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (i : ℕ) (hi : i<a.words*w) (s : Bank w) (m : Memory w)
    (h : State a f.stride w original i (.ofWords s m)) :
    BoundedRun pub mac copyStripeBit s m copyStripeBit.slots (State a f.stride w original (i+1)) := by
  let z := NatState.ofWords s m
  change State a f.stride w original i z at h
  obtain ⟨hone,hoff,hb,hd,hs,hn,hi',hm⟩ := h
  have before := (a.src_lt space hi).trans_le fit.input
  have atSource : z.mem (a.src f.stride i) = original (a.src f.stride i) :=
    (congrFun hm _).trans (a.image_outside original (Or.inl (by have := space.afterFrame; omega)))
  have srcRoom := lt_trans before (pub 0).isLt
  have destRoom := space.denseFit
  have safe : copyStripeBit.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,hi',hs,hoff,hb,hd,hone,space.positive]
    dsimp only [Stripe.src] at srcRoom
    omega
  apply (copyStripeBit.runFixed pub mac s m safe).mono le_rfl
  intro z' hz
  rw [hz]
  change State a f.stride w original (i+1) (copyStripeBit.fixedEval (readings pub) z)
  constructor
  case mem =>
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd]
    change Function.update z.mem (a.dense+i) (z.mem (a.src f.stride i)) = _
    rw [atSource,hm,image_succ]
  all_goals
    simp (config := {decide := true}) [copyStripeBit,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      hi',hs,hoff,hb,hd,hone,hn]

/-- A caller with a different startup frame can reuse the same native stripe loop.
The seven registers give unit, offset, stripe width, dense base, processor stride,
bit count and the initial zero index. -/
theorem copyStripeLoop_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) (one : (s 1).val = 1) (off : (s 6).val = a.offset)
    (width : (s 7).val = a.width) (dst : (s 8).val = a.dense) (stride : (s 11).val = f.stride)
    (count : (s 12).val = a.words*w) (zero : (s 13).val = 0) :
    ∃ es z, Runs pub mac (.whileLt 13 12 copyStripeBit) s m es z (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ (a.words*w)*(copyStripeBit.slots+1)+1 := by
  let I := State a f.stride w (readings m)
  have init : I 0 (.ofWords s m) := ⟨one,off,width,dst,stride,count,zero,by
    funext i; simp [Stripe.image,NatState.ofWords]⟩
  obtain ⟨es,z,mz,run,ct,h⟩ := run_counted_loop pub mac 13 12 copyStripeBit (a.words*w) copyStripeBit.slots I
    (fun _ _ h => ⟨h.cursor,h.count⟩) (fun i hi => copy_run a f pub mac _ fit space i hi) 0 (Nat.zero_le _) s m init
  have out : mz = a.image f.stride m (a.words*w) := by
    funext i
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,apply_ite Fin.val] using congrFun h.mem i
  exact ⟨es,z,out ▸ run,by simpa only [Nat.sub_zero] using ct⟩

/-- Actual word loads deinterleave the complete serialized advice with nine ordinary
instructions and one loop guard per bit. The postcondition gives every memory word. -/
theorem readStripe_runs {w : ℕ} (a : Stripe) (f : BroadcastFrame) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (frame : f.At (readings pub) (readings m))
    (given : a.At w (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (space : a.Fits f w (pub 0).val) :
    ∃ es t, Runs pub mac readStripe s m es t (a.image f.stride m (a.words*w)) ∧
      traceCost es ≤ beginStripe.slots+(a.words*w)*(copyStripeBit.slots+1)+1 := by
  obtain ⟨es,t,mt,setup,ct,h⟩ := setup_run a f pub mac s m frame given fit space
  have same : mt = m := by
    funext j
    apply Fin.ext
    simpa only [NatState.ofWords,readings,Stripe.image,Nat.not_lt_zero,and_false,ite_false] using congrFun h.mem j
  subst mt
  obtain ⟨fs,z,loop,ft⟩ := copyStripeLoop_runs a f pub mac t m fit space h.one h.offset h.width h.dest
    h.strideEq h.count h.cursor
  refine ⟨_,z,setup.seq loop,?_⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMPayload
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Literal length is independent of query values and private guesses. -/
theorem payload_length (base start : ℕ) (c : Circuit (Fin u ⊕ Fin v) k) (src : Fin u → ℕ) :
    (payload w base start c src).length = 6+3*k+u := by
  simp [payload,headerWords,adviceData_length]; omega

/-- Split a contiguous word array at the known first-block length. -/
theorem Words.append {m : Memory w} {start : ℕ} {xs ys : List (Word w)}
    (h : Words m start (xs++ys)) : Words m start xs ∧ Words m (start+xs.length) ys := by
  constructor
  · intro i
    exact (h ⟨i.val,by simp; omega⟩).trans (List.getElem_append_left i.isLt)
  · intro i
    have hx := h ⟨xs.length+i.val, by simp⟩
    simpa [Nat.add_assoc,List.getElem_append_right] using hx

/-- The bit packing routine reproduces the original word array. -/
theorem words_after_pack (m : Memory w) (start : ℕ) (xs : List (Word w)) :
    Words (DiagonalTallyBits.outputMemory m start (xs.map BurstRAM.wordBits)) start xs := by
  intro i
  rw [DiagonalTallyBits.outputMemory_word m start _ i.val (by simp), List.getElem_map,
    TapeWord.value_wordBits]
  exact Fin.ext (word_val w _ xs[i.val].isLt)

/-- The advised words split into a valid six-word header, the circuit's
three-word records, and the address of each public bit. -/
theorem payload_parts {m : Memory w} {base start : ℕ} {c : Circuit (Fin u ⊕ Fin v) k}
    {src : Fin u → ℕ} (h : Words m start (payload w base start c src)) :
    Words m start (headerWords w (frame base (start+6) c)) ∧ hasAdvice m base (start+6) c ∧
      (∀ i, m (start+6+3*k+i.val) = word w (src i)) := by
  obtain ⟨h₁,hs⟩ := h.append
  obtain ⟨hh,hg⟩ := h₁.append
  refine ⟨hh,hg,?_⟩
  intro i
  have h' := hs ⟨i.val, by simp⟩
  simp [headerWords,adviceData_length] at h'
  convert h' using 2; omega

/-- Reconstruct the semantic source-list contract from real memory words. -/
theorem sourcesAt_of_words (m : Memory w) (ip : ℕ) (xs : List (ℕ × Bool))
    (ha : Words m ip (xs.map (word w ∘ Prod.fst)))
    (hb : ∀ t ∈ xs, t.1 < 2^w ∧ m t.1 = wordBit w t.2) : sourcesAt m ip xs := by
  induction xs generalizing ip with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h₀ := ha ⟨0,by simp⟩
    have h := hb (a,b) (by simp)
    refine ⟨by simpa using h₀,h.1,h.2,ih (ip+1) ?_ (fun t ht => hb _ (by simp [ht]))⟩
    intro i
    have h' := ha ⟨i.val+1,by simpa using i.isLt⟩
    simpa [Nat.add_assoc,Nat.add_comm 1] using h'

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalResidueRAMStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Directly reading the six known header words yields precisely the register
frame accepted by the generic native entry evaluator. -/
theorem loadHeader_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (d : Frame)
    (hp : s 48 = word w start) (hone : s 63 = 1) (hf : start+5 < 2^w)
    (h : Words m start (headerWords w d)) :
    ∃ z, Exact pub mac loadHeader s m [] 12 z m ∧ d.loaded z := by
  let e := effect false s m loadHeader
  refine ⟨e.bank,⟨e.trace,effect_runs pub mac false s m loadHeader (by decide),?_⟩,?_⟩
  · simp [e,loadHeader,operand,Code.block,effect,TraceOK,tick]
  · have atField (n : ℕ) (hn : n<6) := h ⟨n,hn⟩
    have step (a : ℕ) : word w a+1 = word w (a+1) := (word_add w a 1).symm
    simp only [Frame.loaded,e,loadHeader,operand,Code.block,effect]
    simp [BinaryOp.eval, Function.update, hp,hone,step,-word_add,Nat.add_assoc]
    simp only [word_val w start (by omega),word_val w (start+1) (by omega),
      word_val w (start+2) (by omega),word_val w (start+3) (by omega),
      word_val w (start+4) (by omega),word_val w (start+5) hf]
    exact ⟨atField 0 (by decide),atField 1 (by decide),atField 2 (by decide),
      atField 3 (by decide),atField 4 (by decide),atField 5 (by decide)⟩

end DiagonalResidueRAM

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

/-- Each chunk is the reverse of the named geometry wires for that word. -/
theorem chunk_eq (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    (chunks t x)[i.val]'(by simp) =
      (List.ofFn fun j => (t.bit i j).read id x (t.program.run x)).reverse := by
  simp [chunks,refChunks,readBit,List.map_reverse, List.map_ofFn, Function.comp_def]

/-- All output chunks have the frame's specified bit width, including width zero. -/
theorem chunk_width (t : Table σ o b) (x : σ → Bool) (bits : List Bool)
    (h : bits ∈ chunks t x) : bits.length = b := by
  obtain ⟨_,hr,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  simp

/-- Reversing the named wires changes an MSB-first word into its LSB-first
representation with the identical natural value. -/
theorem value_reverse_ofFn (bits : Fin b → Bool) :
    TapeWord.value (List.ofFn bits).reverse = ParseBatchSort.value bits := by
  induction b with
  | zero => simp [TapeWord.value,ParseBatchSort.value]
  | succ b ih =>
    rw [List.ofFn_succ,List.reverse_cons,TapeWord.value_append,ParseBatchSort.value,ih]
    simp [TapeWord.value, Nat.mul_comm, Nat.add_comm]

/-- The packed RAM word has the same numerical value as the original geometry word. -/
theorem chunk_value (t : Table σ o b) (x : σ → Bool) (i : Fin o) :
    TapeWord.value ((chunks t x)[i.val]'(by simp)) =
      ParseBatchSort.value (fun j => (t.bit i j).read id x (t.program.run x)) := by
  rw [chunk_eq,value_reverse_ofFn]

/-- The bit stream gathered through the directory is the concatenation of the packed chunks. -/
theorem outputPairs_bits (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b) (x : Fin u ⊕ Fin v → Bool) :
    (outputPairs base t x).map Prod.snd = (chunks t x).flatten := by
  simp only [outputPairs,List.map_map, Function.comp_def, List.map_flatten, chunks]

/-- Every selected output points into the finite valuation bank, including repeated references. -/
theorem outputPairs_address_lt (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    p.1 < gateBase base u v + t.size := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact address_lt base r

/-- The actual literal words and the gate-memory invariant supply the guard operand and
the complete indirect address/bit stream required by the native output reader. -/
theorem references_loaded (base ptr : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (m : Memory w)
    (advice : Words m ptr (referenceWords w base t))
    (run : Knows base x y (t.program.run (Sum.elim x y)) m)
    (fit : gateBase base u v + t.size ≤ 2^w) :
    m ptr = word w (address base t.valid) ∧
      m (address base t.valid) = wordBit w (validBit t (Sum.elim x y)) ∧
      sourcesAt m (ptr+1) (outputPairs base t (Sum.elim x y)) := by
  change Words m ptr ([word w (address base t.valid)] ++ _) at advice
  obtain ⟨first,rest⟩ := advice.append
  refine ⟨by simpa using first ⟨0, by simp⟩,run t.valid,?_⟩
  apply sourcesAt_of_words
  · simpa only [outputPairs,List.map_map,Function.comp_def,List.length_singleton] using rest
  · intro pair hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨(address_lt base r).trans_le fit, run r⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsStep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem word_sum {s : Bank w} {u v : Reg} {a b : ℕ}
    (hu : readings s u = a) (hv : readings s v = b) (fit : a+b < 2^w) :
    (s u + s v).val = a+b := by
  change ((s u).val+(s v).val) % 2^w = a+b
  rw [show (s u).val = a from hu, show (s v).val = b from hv, Nat.mod_eq_of_lt fit]

private theorem Ready.agree {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (he : SamePrefix s t) : Ready L x t := h.congr fun i hi => congrArg Fin.val (he i hi)

private theorem Ready.advance {L : Layout} {x : ℕ} {s t : Bank w} (h : Ready L x s)
    (hx : x < L.count) (he : SamePrefix (Function.update s 6 (s 6+s 1)) t) :
    Ready L (x+1) t := by
  have fit : x+1 < 2^w := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) (h.count ▸ (s 7).isLt)
  have h6 := word_sum h.cursor h.one fit
  have hup : Ready L (x+1) (Function.update s 6 (s 6+s 1)) := by
    rcases h with ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    constructor <;> simp (config := {decide := true}) only [readings, Function.update_apply, ite_false,
      ite_true] at * <;> assumption
  exact hup.agree he

private theorem zeroBit (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (L : Layout) (x : ℕ) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.copy 15 2) s m es t m ∧ traceCost es = 1 ∧
      es.flatMap TeamRAM.Event.choices = [] ∧ Ready L x t ∧ t 15 = 0 := by
  refine ⟨_,_,Runs.localStep m rfl rfl, rfl, rfl, h.agree ?_, ?_⟩
  · intro i hi
    have ne : i ≠ 15 := by intro he; subst i; omega
    simp [ne]
  · exact (Function.update_self ..).trans (Fin.ext h.zero)

private theorem chooseRealPin_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros chooseRealPin s m es t
      (Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x))) ∧
      traceCost es ≤ 10 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ Ready L x t ∧
      t 15 = Fin.ofNat _ b.toNat := by
  obtain ⟨es,t,r,ct,hr,h14⟩ := fetchLivePin_run L x pub macros m s h hl ha
  obtain ⟨fs,z,q,cs,hs,hpref,hbit⟩ := realTail_run pub macros t m b
  have read : t 14 = m (livePinAddress L.teams L.literal L.link x) := Fin.ext h14
  rw [word_sum hr.hbase hr.cursor hc, read] at q
  refine ⟨es++fs,z, r.seq q, ?_, ?_, hr.agree hpref, ?_⟩
  · have : fetchLivePin.slots = 6 := rfl
    have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]
    omega
  · simp [List.flatMap_append, noChoices r (by rfl), hs]
  · rw [hbit]
    cases b
    · exact Fin.ext hr.zero
    · apply Fin.ext
      change (t 1).val = 1 % 2^w
      exact hr.one.trans (Nat.mod_eq_of_lt (hr.one ▸ (t 1).isLt)).symm

private theorem condition_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool)
    (h : Ready L x s) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros condition s m es t
      (if L.active x then Function.update m (L.hbase+x) (m (livePinAddress L.teams L.literal L.link x)) else m) ∧
      traceCost es ≤ 12 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L x t ∧
      t 15 = (if L.active x then Fin.ofNat _ b.toNat else 0) := by
  have he : s 0 = s 2 ↔ L.team = 0 := (Fin.ext_iff).trans (by change readings s 0 = readings s 2 ↔ _; rw [h.team,h.zero])
  have hw : s 6 < s 8 ↔ x < L.width := by change readings s 6 < readings s 8 ↔ _; rw [h.cursor,h.width]
  by_cases ht : L.team = 0
  · by_cases hh : x < L.width
    · have hact : L.active x := ⟨ht,hh⟩
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := chooseRealPin_run L x pub macros m s b h hl ha (hc hact)
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_left hact]
        exact .ifLt (by rw [ite_eq_left (hw.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
    · have hact : ¬ L.active x := fun a => hh a.2
      obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
      refine ⟨tick w :: tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
      · rw [ite_eq_left (he.mpr ht), ite_eq_right hact]
        exact .ifLt (by rw [ite_eq_right (hw.not.mpr hh)]; exact r)
      · change 1+(1+traceCost es) ≤ 12; omega
      · simp [tick,stepBits,hact,bs]
      · simpa [hact] using hb
  · have hact : ¬ L.active x := fun a => ht a.1
    obtain ⟨es,t,r,ct,bs,hr,hb⟩ := zeroBit pub macros s m L x h
    refine ⟨tick w :: es,t,.ifEq ?_, ?_, ?_, hr, ?_⟩
    · rw [ite_eq_right (he.not.mpr ht), ite_eq_right hact]
      exact r
    · change 1+traceCost es ≤ 12; omega
    · simp [tick,stepBits,hact,bs]
    · simpa [hact] using hb

/-- One actual evaluation-loop iteration costs at most sixteen ticks, records its guess
only on the real prefix, preserves the frame registers and makes precisely the prescribed
physical memory updates. -/
theorem preparePinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (b : Bool) (h : Ready L x s)
    (hx : x < L.count) (hl : 0<L.literal)
    (ha : livePinAddress L.teams L.literal L.link x < 2^w) (hi : L.ibase+x < 2^w)
    (hc : L.active x → L.hbase+x < 2^w) :
    ∃ es t, Runs pub macros preparePinStep s m es t (nextMemory L x m b) ∧
      traceCost es ≤ 16 ∧ es.flatMap TeamRAM.Event.choices = stepBits L x b ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,ct,bs,hr,hv⟩ := condition_run L x pub macros m s b h hl ha hc
  obtain ⟨fs,z,q,cs,hs,pref⟩ := stepTail_run pub macros t _
  rw [word_sum hr.ibase hr.cursor hi, hv] at q
  refine ⟨es++fs,z, ?_, ?_, ?_, hr.advance hx pref⟩
  · have run := r.seq q
    by_cases act : L.active x <;> simpa only [preparePinStep, condition, stepTail, Code.block,
      nextMemory, act, ite_true, ite_false] using run
  · have hcost : traceCost (es++fs) = traceCost es + traceCost fs := VPVNP.RAMBuckets.cost_append ..
    rw [hcost, cs]; omega
  · simp only [List.flatMap_append, bs, hs, List.append_nil]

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

/-- Choices are exactly the genuine prefix on team zero. -/
theorem preparedBits_eq (L : Layout) (guess : ℕ → Bool) (k : ℕ) :
    preparedBits L guess k =
      List.ofFn (fun j : Fin (if L.team = 0 then min k L.width else 0) => guess j.val) := by
  induction k with
  | zero => simp [preparedBits]
  | succ k ih =>
    rw [preparedBits, ih]
    by_cases h : L.team = 0
    · by_cases hk : k < L.width
      · simp only [h, stepBits, Layout.active, hk, true_and, ite_true, Nat.min_eq_left hk.le,
          Nat.min_eq_left (Nat.succ_le_of_lt hk), Fin.val_cast, List.ofFn_succ',
          List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
      · simp [h, stepBits, Layout.active, hk, Nat.min_eq_right (Nat.le_of_not_gt hk),
          Nat.min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_gt hk))]
    · simp [h, stepBits, Layout.active]

private theorem prepare_loop (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (guess : ℕ → Bool) (m : Memory w) (fits : LoopFits w L) (k x : ℕ)
    (he : x+k = L.count) (s : Bank w) (h : Ready L x s) :
    ∃ es t, Runs pub macros (.whileLt 6 7 preparePinStep) s (preparedMemory L guess m x) es t
        (preparedMemory L guess m L.count) ∧ traceCost es ≤ 17*k+1 ∧
      preparedBits L guess x ++ es.flatMap TeamRAM.Event.choices = preparedBits L guess L.count ∧
      Ready L L.count t := by
  induction k generalizing x s with
  | zero =>
    have hx : x = L.count := by omega
    subst x
    have hg : ¬ s 6 < s 7 := by
      change ¬ readings s 6 < readings s 7
      rw [h.cursor, h.count]
      omega
    refine ⟨_, s, Runs.whileDone hg, ?_, ?_, h⟩
    · exact le_rfl
    · simp [tick]
  | succ k ih =>
    have hx : x < L.count := by omega
    have hg : s 6 < s 7 := by
      change readings s 6 < readings s 7
      rwa [h.cursor, h.count]
    obtain ⟨es, u, r, cost, bits, hu⟩ := preparePinStep_run L x pub macros
      (preparedMemory L guess m x) s (guess x) h hx fits.literal (fits.live x hx)
      (fits.substitute x hx) (fits.copy x hx)
    obtain ⟨fs, t, r', cost', bits', ht⟩ := ih (x+1) (by omega) u hu
    refine ⟨_, t, Runs.whileStep hg r r', ?_, ?_, ht⟩
    · change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      omega
    · simp only [tick, List.flatMap_cons, List.nil_append, List.flatMap_append, bits]
      simpa only [preparedBits, List.append_assoc] using bits'

/-- Running the actual preparation program produces the full scratch state, records precisely
the active guessed word, and costs at most seventeen ticks per physical slot plus setup. -/
theorem preparePins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (guess : ℕ → Bool) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ es t, Runs pub macros preparePins s m es t (preparedMemory L guess m L.count) ∧
      traceCost es ≤ pinSetup.slots + 17*L.count + 1 ∧
      es.flatMap TeamRAM.Event.choices =
        List.ofFn (fun j : Fin (if L.team = 0 then L.width else 0) => guess j.val) ∧
      Ready L L.count t := by
  obtain ⟨es,u,r,ct,hr⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  obtain ⟨fs,t,r',ct',hb,hr'⟩ := prepare_loop L pub macros guess m fits L.count 0 (by omega) u hr
  refine ⟨_, t, r.seq r', ?_, ?_, hr'⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    omega
  · simp only [List.flatMap_append, noChoices r (by decide), List.nil_append]
    simpa only [preparedBits, List.nil_append, preparedBits_eq, Nat.min_eq_right hwidth, Fin.val_cast] using hb

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsComplete
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

/-- Section 11's substituted-index choices are in bijection with all returns of the
physical native fragment. Each return has positive sign, uses precisely its bit string,
fits the stated clock, and produces the specified copy of the live and substituted pins. -/
theorem preparePins_exact {w : ℕ} (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (hwidth : L.width ≤ L.count) (fits : LoopFits w L) :
    ∃ E : (Fin L.guessWidth → Bool) ≃ Return pub macros s m, ∀ b,
      (E b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost (E b).val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ (E b).val.1, e.sign = .plus) ∧ Ready L L.count (E b).val.2.1 ∧
      (E b).val.2.2 = preparedMemory L (extendGuess b) m L.count := by
  have complete (b : Fin L.guessWidth → Bool) : ∃ z : Return pub macros s m,
      z.val.1.flatMap TeamRAM.Event.choices = List.ofFn b ∧
      traceCost z.val.1 ≤ pinSetup.slots + 17*L.count + 1 ∧
      (∀ e ∈ z.val.1, e.sign = .plus) ∧ Ready L L.count z.val.2.1 ∧
      z.val.2.2 = preparedMemory L (extendGuess b) m L.count := by
    obtain ⟨es,t,r,ct,bits,hr⟩ := preparePins_run L pub macros m s (extendGuess b) frame hframe
      ht hs hc hwidth fits
    refine ⟨⟨⟨es,t,_⟩,r⟩, ?_, ct, preparePins_positive r, hr, rfl⟩
    change es.flatMap TeamRAM.Event.choices = _
    rw [bits]
    apply congrArg List.ofFn
    funext i
    exact dite_eq_left i.isLt
  choose run effects using complete
  exact ⟨returnEquiv run (fun b => (effects b).1), effects⟩

end RoutingISA.Pins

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

variable {w : ℕ}

/-- Native effects of the header reads, including a constant, input, or gate
selected by the first reference. The initial bank may be arbitrary. -/
theorem loadOutput_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (a : ℕ) (valid : Bool)
    (h : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : a < 2^w)
    (href : m l.refs = word w a) (hv : m a = wordBit w valid) :
    ∃ z, Exact pub mac loadOutput s m [] 24 z m ∧
      (l.gatherFrame valid).stable z ∧ z 40 = word w l.temp ∧ z 41 = 0 ∧
      z 42 = word w (l.refs+1) := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m loadFields
  have first : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep m rfl rfl, by simp [TraceOK,tick]⟩
  have rest : Exact pub mac loadFields t m [] 23 e.bank m :=
    ⟨_,effect_runs pub mac false t m loadFields (by decide),
      by simp [loadFields,readField,Code.block,effect,TraceOK,tick]⟩
  refine ⟨e.bank,first.seq rest,?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have val (n : ℕ) (hn : n ≤ 108) : ((pub 0)+word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [e,loadFields,readField,Code.block,effect,Frame.stable,Frame.loaded,Layout.gatherFrame]
  simp [BinaryOp.eval,t,Function.update]
  change ((m ((pub 0)+word w 105).val = word w l.temp ∧
    m ((pub 0)+word w 107).val = word w l.count ∧
    m ((pub 0)+word w 108).val = word w l.width ∧
    m ((pub 0)+word w 106).val = word w l.dest ∧
    m (m (m ((pub 0)+word w 104).val).val).val = word w valid.toNat ∧
    m ((pub 0)+word w 107).val * m ((pub 0)+word w 108).val = word w (l.count*l.width)) ∧ (1 : Word w) = 1) ∧
    m ((pub 0)+word w 105).val = word w l.temp ∧ m ((pub 0)+word w 104).val + 1 = word w l.refs+1
  rw [val 104 (by decide),val 105 (by decide),val 106 (by decide),val 107 (by decide),
    val 108 (by decide),h₀,h₁,h₂,h₃,h₄,word_val _ _ hr,href,word_val _ _ ha,hv,word_mul]
  simp [wordBit,word]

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

/-- Coordinate reads of the flattened bit stream supply every consecutive output word. -/
theorem wordsAt_of_get (m : Memory w) (p : ℕ) (xs : List (List Bool))
    (h : ∀ i : Fin xs.flatten.length, (m (p+i.val)).val = xs.flatten[i.val].toNat) :
    WordsAt m p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨bitsAt_of_get _ _ _ (fun i => ?_), ih (p+b.length) ?_⟩
    · simpa [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩
    · intro i
      simpa [Nat.add_assoc,List.getElem_append_right] using h ⟨b.length+i.val, by simpa only [List.flatten_cons,List.length_append,Nat.add_lt_add_iff_left] using i.isLt⟩

/-- The decoded output word in the specified result array. -/
theorem resultMemory_word (m : Memory w) (l : Layout) (xs : List (List Bool))
    (i : Fin xs.length) : resultMemory m l xs (l.dest+i.val) = word w (VPVNP.TapeWord.value xs[i.val]) :=
  DiagonalTallyBits.outputMemory_word _ _ _ _ i.isLt

/-- Both writes have disjoint explicit footprints. -/
theorem resultMemory_outside (m : Memory w) (l : Layout) (xs : List (List Bool)) (a : ℕ)
    (h₁ : a < l.dest ∨ l.dest+xs.length ≤ a) (h₂ : a < l.temp ∨ l.temp+xs.flatten.length ≤ a) :
    resultMemory m l xs a = m a :=
  (DiagonalTallyBits.outputMemory_outside _ _ _ _ h₁).trans (putBits_outside _ _ _ _ h₂)

private theorem packOperands_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (valid : Bool)
    (hs : (l.gatherFrame valid).stable s) :
    ∃ z, Exact pub mac packOperands s m [] 5 z m ∧ z 50 = word w l.temp ∧
      z 51 = word w l.count ∧ z 52 = word w l.width ∧ z 53 = word w l.dest ∧ z 63 = 1 := by
  let e := effect false s m packOperands
  refine ⟨e.bank,⟨_,effect_runs pub mac false s m packOperands (by decide),?_⟩,?_⟩
  · simp [packOperands,Code.block,effect,TraceOK,tick]
  · simp [e,packOperands,Code.block,effect,Function.update]
    exact ⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,hs.1.2.2.2.1,hs.2.1⟩

/-- A valid gate table supplies the actual source-address stream and the words
at those sources. The fixed machine produces exactly the packed array. -/
theorem code_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (sources : List (ℕ × Bool)) (xs : List (List Bool))
    (hf : l.Fits w) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (ha : validAddr < 2^w) (href : m l.refs = word w validAddr) (hv : m validAddr = wordBit w true)
    (hsrc : sourcesAt m (l.refs+1) sources)
    (hdis : ∀ t ∈ sources, t.1 < l.temp ∨ l.temp+l.count*l.width ≤ t.1)
    (hbits : sources.map Prod.snd = xs.flatten) (hcount : xs.length = l.count)
    (hwords : ∀ b ∈ xs, b.length = l.width) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l xs) := by
  have limit := hf.refsEnd
  have sep := hf.tempEnd
  have dest := hf.destEnd
  have hw : 1 < 2^w := by omega
  have len (ys : List (List Bool)) (hy : ∀ b ∈ ys, b.length = l.width) :
      ys.flatten.length = ys.length*l.width := by
    induction ys with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
      rw [hy b (by simp),ih (fun t ht => hy t (by simp [ht])), Nat.add_comm]
  have hlen : sources.length = l.count*l.width := by
    simpa [len xs hwords,hcount] using congrArg List.length hbits
  obtain ⟨u,first,hu,h40,h41,h42⟩ :=
    loadOutput_runs pub mac s m l validAddr true hframe hb (by omega) ha href hv
  obtain ⟨t,gather,ht⟩ := gather_loop pub mac (l.gatherFrame true) u m l.temp (l.refs+1) 0 sources
    hu h40 h41 h42 (by simpa [Layout.gatherFrame] using hlen)
    (by change l.count*l.width < _; omega) hsrc (by omega) (by omega)
    (fun a ha => by simpa only [hlen] using hdis a ha)
  rw [hbits,hlen] at gather
  let mt := putBits m l.temp xs.flatten
  obtain ⟨p,install,hp₀,hp₁,hp₂,hp₃,hp₄⟩ := packOperands_runs pub mac t mt l true ht
  have bits : WordsAt mt l.temp xs := wordsAt_of_get _ _ _ fun i => by
    rw [show mt (l.temp+i.val) = _ from putBits_get m l.temp xs.flatten i,wordBit_val hw]
  obtain ⟨es,z,packed,tr,_,_,_⟩ := DiagonalTallyBits.pack_runs pub mac p mt xs
    (p := l.temp) (d := l.dest) (width := l.width)
    (hp₀ ▸ word_val _ _ (by omega)) (hp₃ ▸ word_val _ _ (by omega))
    (by rw [hp₁,word_val _ _ (by omega),hcount])
    (hp₂ ▸ word_val _ _ (hf.width.trans_lt (Nat.lt_pow_self (by decide))))
    (hp₄ ▸ word_val w 1 hw) hf.width hwords (by rw [hcount]; omega)
    (by rw [hcount]; exact dest) (by rw [hcount]; exact hf.separated) bits
  have packRun : Exact pub mac DiagonalTallyBits.pack p mt [] (DiagonalTallyBits.ticks l.count l.width) z
      (resultMemory m l xs) := ⟨es,packed,hcount ▸ tr⟩
  obtain ⟨fs,body,ticksBody⟩ := gather.seq (install.seq packRun)
  have ok : u 36 = u 38 := hu.1.2.2.2.2.1.trans hu.2.1.symm
  have branch : Exact pub mac (.ifEq 36 38 scatter .reject) u m []
      (7*(l.count*l.width)+1 + (5+DiagonalTallyBits.ticks l.count l.width)+1) z (resultMemory m l xs) :=
    ⟨_,.ifEq (by simpa only [ite_eq_left ok,scatter] using body),ticksBody.cons_tick⟩
  exact ⟨z,first.seq branch⟩

/-- A zero validity bit prevents any returning execution on any choice tape. -/
theorem invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (validAddr : ℕ) (hframe : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : validAddr < 2^w) (href : m l.refs = word w validAddr)
    (hv : m validAddr = wordBit w false) {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨u,⟨ds,first,_⟩,hu,_,_,_⟩ := loadOutput_runs pub mac s m l validAddr false hframe hb hr ha href hv
  have zero : u 36 = 0 := hu.1.2.2.2.2.1
  have ne : u 36 ≠ u 38 := by
    rw [zero,hu.2.1]
    intro h
    have hh := congrArg Fin.val h
    rw [show (1 : Word w).val = 1 from word_val w 1 (by omega)] at hh
    simp at hh
  intro r
  cases r with
  | atom h => cases h
  | seq a b =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) a
    cases b with
    | atom h => cases h
    | ifEq branch =>
      rw [ite_eq_right ne] at branch
      cases branch with
      | atom _ h => cases h

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceLiteral
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Serialization has exactly the native word width times the payload word count. -/
theorem serialized_length {w : ℕ} (xs : List (Word w)) : (serialized xs).length = xs.length*w := by
  induction xs with
  | nil => simp [serialized]
  | cons x xs ih => simp [serialized,wordBits,List.length_cons,Nat.succ_mul] at ih ⊢; omega

/-- Each serialized bit can be read at its precise physical address in the RAM initialized
from the installed processor fields. The final processor may carry a partial stripe. -/
theorem Stripe.installed_bit {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (bits : List Bool) (m : Memory w) (image : (a.install P bits).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal)
    (capacity : bits.length ≤ L.processors*a.width) (i : Fin bits.length) :
    m (a.src L.stride i.val) = DiagonalResidueRAM.word w (bits[i.val].toNat) := by
  let p : Fin L.processors := ⟨i.val/a.width,(Nat.div_lt_iff_lt_mul widthPos).mpr (i.isLt.trans_le capacity)⟩
  have ht := Nat.mod_lt i.val widthPos
  let j : Fin L.literal := ⟨a.offset+i.val%a.width,by omega⟩
  have hp := image.literal p j
  rw [src,Nat.add_assoc]
  change m (p.val*L.stride+j.val) = _
  rw [hp]
  have hj : j.val < (P.literal p).length := (P.literal_length p).symm ▸ j.isLt
  have hindex : p.val*a.width+(j.val-a.offset) = i.val := by
    dsimp only [p,j]
    rw [Nat.add_sub_cancel_left,Nat.div_add_mod']
  have guard : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p.val*a.width+(j.val-a.offset)<bits.length :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left ht _,hindex ▸ i.isLt⟩
  simp [TeamTapeInputEmit.headerWord,install,literal,hj,guard,hindex,i.isLt]
  rfl

/-- After the native deinterleaver, the contiguous bit words satisfy the exact
little-endian input relation of the physical payload decoder. -/
theorem Stripe.dense_words {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (xs : List (Word w)) (m : Memory w) (installed : (a.install P (serialized xs)).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal) (count : xs.length = a.words)
    (capacity : a.words*w ≤ L.processors*a.width) (hw : 0<w) :
    DiagonalTallyBits.WordsAt (a.image L.stride m (a.words*w)) a.dense (xs.map wordBits) := by
  apply GeometryOutput.wordsAt_of_get
  intro i
  have size : (serialized xs).length = a.words*w := (serialized_length xs).trans (congrArg (· *w) count)
  have hfit : i.val < a.words*w := size ▸ i.isLt
  rw [a.image_at m hfit]
  have hx := a.installed_bit P (serialized xs) m installed widthPos headRoom (size ▸ capacity) i
  rw [hx]
  apply DiagonalResidueRAM.word_val
  cases (serialized xs)[i.val] <;> simp [Nat.one_lt_two_pow hw.ne']

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryOutputTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM RoutingISA GeometryFrameEncoding DiagonalResidueRAM

variable {o b w u v : ℕ}

/-- Exact number of temporary one-word bits written for the complete geometry output. -/
theorem chunks_flatten_length {σ : Type*} (t : Table σ o b) (x : σ → Bool) :
    (chunks t x).flatten.length = o*b := by
  rw [List.length_flatten,
    List.map_eq_replicate_iff.mpr (chunk_width t x), List.sum_replicate_nat, chunks_length]

private theorem base_le_address {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    base ≤ address base r := by
  cases r with
  | const b => simp [address]
  | var i => cases i <;> simp [address] <;> omega
  | gate i => simp [address,gateBase]; omega

/-- Each gathered output is a constant, input or gate inside the shared valuation bank. -/
theorem outputPairs_address_range (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u ⊕ Fin v → Bool) (p : ℕ × Bool) (hp : p ∈ outputPairs base t x) :
    base ≤ p.1 ∧ p.1 < gateBase base u v + t.size := by
  refine ⟨?_,outputPairs_address_lt base t x p hp⟩
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact base_le_address base r

/-- A valid typed table returns the specified packed words after exactly the native output
tick count. Either ordering of the temporary buffer and the valuation bank is allowed. -/
theorem table_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (count : l.count = o) (width : l.width = b)
    (fit : l.Fits w) (loaded : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w)
    (disjoint : l.temp+o*b ≤ base ∨ gateBase base u v + t.size ≤ l.temp)
    (valid : validBit t (Sum.elim x y) = true) :
    ∃ z, Exact pub mac code s m [] (ticks l.count l.width) z (resultMemory m l (chunks t (Sum.elim x y))) := by
  obtain ⟨ref,bit,src⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [valid] at bit
  refine code_runs pub mac s m l (address base t.valid) (outputPairs base t _) (chunks t _) fit loaded hb
    ((address_lt base t.valid).trans_le bound) ref bit src ?_ (outputPairs_bits ..)
    ((chunks_length ..).trans count.symm) (fun bs h => (chunk_width t _ bs h).trans width.symm)
  intro p hp
  obtain ⟨lo,hi⟩ := outputPairs_address_range base t _ p hp
  rw [count,width]
  exact disjoint.elim (fun h => .inr (h.trans lo)) (fun h => .inl (hi.trans_le h))

/-- If the typed validity reference evaluates to false, the native output interpreter
rejects before either write loop. This holds for every event trace and final state. -/
theorem table_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base : ℕ) (t : Table (Fin u ⊕ Fin v) o b)
    (x : Fin u → Bool) (y : Fin v → Bool) (fit : l.Fits w) (loaded : l.loaded pub m)
    (hb : (pub 0).val+108 < 2^w) (advice : Words m l.refs (referenceWords w base t))
    (knows : Knows base x y (t.program.run (Sum.elim x y)) m)
    (bound : gateBase base u v + t.size ≤ 2^w) (invalid : validBit t (Sum.elim x y) = false)
    {es z mz} : ¬ Runs pub mac code s m es z mz := by
  obtain ⟨ref,bit,_⟩ := references_loaded base l.refs t x y m advice knows bound
  rw [invalid] at bit
  have hr := fit.refsEnd
  exact invalid_no_run pub mac s m l (address base t.valid) loaded hb (by omega)
    ((address_lt base t.valid).trans_le bound) ref bit

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Reading the geometry directory sets all pack operands, without modifying memory. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : frame98 pub m dense start count)
    (hb : (pub 0).val+101 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m registers
  have rd : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep _ rfl rfl, by simp [TraceOK,tick]⟩
  have tr : TraceOK e.trace [] 14 := by simp [e,registers,readField,Code.block,effect,TraceOK,tick]
  have rs : Exact pub mac registers t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m registers (by decide),tr⟩
  refine ⟨e.bank,rd.seq rs,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 101) : ((pub 0) + word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val w n (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [e,registers,readField,Code.block,effect]
  simp [BinaryOp.eval,t,Function.update]
  change m ((pub 0)+word w 98).val = _ ∧ m ((pub 0)+word w 99).val = _ ∧
    m ((pub 0)+word w 100).val = _ ∧ m ((pub 0)+word w 101).val = _ ∧ _ ∧ _
  rw [val 98 (by decide),val 99 (by decide),val 100 (by decide),val 101 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 99).val = _
  rw [val 99 (by decide)]
  exact h₁

end GeometryAdvicePrepare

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

private theorem constants_outside (m : Memory w) {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

/-- Gathered cells realize the query and both constants, including an empty query. -/
theorem queryMemory_loaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (queryMemory m base x) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [queryMemory, putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa [queryMemory] using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

/-- The writes leave all cells outside the constant/query interval untouched. -/
theorem queryMemory_outside (m : Memory w) (base : ℕ) (x : Fin u → Bool) (a : ℕ)
    (h : a<base ∨ base+2+u ≤ a) : queryMemory m base x a = m a := by
  rw [queryMemory, putBits_outside _ _ _ _ (by simp; omega)]
  exact constants_outside _ (by omega)

/-- The six header probes and indirect input gathers preserve all gate records and the
output-reference suffix. This contract gives the complete post-gather memory. -/
theorem headerGather_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool)
    (hp : s 48 = word w start) (hone : s 63 = 1)
    (hv : gateBase base u 0 + k ≤ start) (hf : start+(6+3*k+u) < 2^w)
    (srcFit : ∀ i, src i < 2^w) (srcQuery : ∀ i, src i < base ∨ base+2+u ≤ src i)
    (hsrc : ∀ i, m (src i) = wordBit w (x i))
    (hwords : Words m start (payload w base start c src)) :
    ∃ z, Exact pub mac (.seq loadHeader gather) s m [] (12+(11+(7*u+1))) z (queryMemory m base x) ∧
      (frame base (start+6) c).loaded z := by
  let d := frame base (start+6) c
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  obtain ⟨head,_,whereAt⟩ := payload_parts hwords
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac s m start d hp hone (by omega) head
  let e := effect false q m gatherSetup
  let m₁ := setConstants m base
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m hload (by change base+1 < _; omega)
  have rs : Exact pub mac gatherSetup q m [] 11 e.bank m₁ := by
    have eqm : (effect false q m gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m _ from constants_outside _ (.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have hsep := srcQuery i
      exact ⟨srcFit i, (constants_outside m (by omega : src i < base ∨ base+2 ≤ src i)).trans (hsrc i)⟩
  obtain ⟨z,rl,hz⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u < _; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := srcQuery i; rw [hxs]; dsimp; omega)
  rw [hb,hxs] at rl
  exact ⟨z,rh.seq (rs.seq rl),hz.1⟩

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePrepare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Native preparation produces the circuit register frame and query bank, preserves
the entire packed packet, and leaves all memory outside its two write intervals intact. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u (6+3*k+u+suffix.length) w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ base+2+u ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  let words := payload w base start c src ++ suffix
  let data := words.map BurstRAM.wordBits
  let count := 6+3*k+u+suffix.length
  have hlen : data.length = count := by simp [data,words,count,payload_length]
  have hp : start+count < 2^w := L.packed
  have hd : dense+count*w < 2^w := L.denseFit
  have hv : gateBase base u 0+k ≤ start := L.valuation
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start count hframe hpub
  obtain ⟨es,b,rb,tb,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro bits h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp [BurstRAM.wordBits])
    (hlen ▸ hd) (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let packed := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks count w) b packed :=
    ⟨es,rb,hlen ▸ tb⟩
  have allWords : Words packed start words := words_after_pack m start words
  have headWords := (Words.append allWords).1
  have sources (i : Fin u) : packed (src i) = wordBit w (x i) :=
    (DiagonalTallyBits.outputMemory_outside m start _ data (hlen ▸ L.sourcePacked i)).trans (hsrc i)
  obtain ⟨z,rg,hload⟩ := headerGather_runs pub mac b packed base start src c x
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) hv
    (by dsimp [count] at hp; omega) L.sourceFit L.sourceQuery sources headWords
  refine ⟨z, queryMemory packed base x, ?_, hload, queryMemory_loaded .., ?_, ?_⟩
  · have run := rt.seq (packRun.seq rg)
    simpa only [prepare,prepareTicks,count,Nat.add_assoc,List.nil_append] using run
  · intro i
    rw [queryMemory_outside packed base x _ (.inr (by unfold gateBase at hv; omega))]
    exact allWords i
  · intro a hval hpack
    rw [queryMemory_outside packed base x a hval]
    exact DiagonalTallyBits.outputMemory_outside _ _ _ _ (hlen ▸ hpack)

/-- Running the staged geometry evaluator materializes every shared gate and returns
the validity bit. The packed references and all memory outside the valuation and
packed regions survive the whole run. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac stage s m [] (stageTicks u k (6+3*k+u+suffix.length) w) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x Fin.elim0)) ∧ z 38 = 1 ∧
      Knows base x Fin.elim0 (c.program.run (Sum.elim x Fin.elim0)) mz ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ gateBase base u 0+k ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  obtain ⟨t,mt,rp,hload,hx,hw,hkeep⟩ := prepare_runs pub mac s m base start dense src c x suffix
    L hpub hframe hbits hsrc
  have hv := L.valuation
  have hp := L.packed
  have hf : (frame base (start+6) c).fits w := ⟨by change gateBase base u 0+k ≤ start+6; omega,
    by change start+6+3*k < _; omega⟩
  obtain ⟨z,mz,rv,hbit,hone,hknows,hstable⟩ :=
    evaluate_stores_preserves pub mac base (start+6) c x Fin.elim0 t mt hf hload hx
      (payload_parts (Words.append hw).1).2.1
  refine ⟨z,mz,?_,hbit,hone,hknows,?_,?_⟩
  · simpa [stage,stageTicks] using rp.seq rv
  · intro i
    rw [hstable _ (.inr (by omega))]
    exact hw i
  · intro a hval hpack
    rw [hstable a (by unfold gateBase at hval ⊢; omega)]
    exact hkeep a (by unfold gateBase at hval; omega) hpack

end GeometryAdvicePrepare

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

/-- The first portion of the physical literal retains the supplied program and its public
parameters verbatim. -/
theorem Layout.literalBit_head (d : Layout) (literalHead : ℕ → ℕ → ℕ → Bool)
    (strings : Fin d.entries → Fin d.description → Bool) (team processor offset : ℕ)
    (h : offset < d.literal - d.literal/2) :
    d.literalBit literalHead strings team processor offset = literalHead team processor offset := by
  simp [literalBit,h]

end Packing.Directory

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

private theorem stage_inputs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    ∃ z mz, Exact pub mac GeometryAdvicePrepare.stage s m []
      (GeometryAdvicePrepare.stageTicks u t.size (packetCount u t.size o b) w) z mz ∧
      l.loaded pub mz ∧ Words mz l.refs (referenceWords w base t) ∧
      Knows base x Fin.elim0 (t.program.run (Sum.elim x Fin.elim0)) mz ∧
      ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
  obtain ⟨z,mz,r,_,_,known,packet,keep⟩ := GeometryAdvicePrepare.stage_runs pub mac s m base start dense src
    t.circuit x (referenceWords w base t)
    (by simpa [packetCount] using L.input) (by have := L.frameFit; omega)
    (by simpa [packetCount] using h.packFrame) h.bits h.sources
  have keep' : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
    simpa only [packetCount,referenceWords_length] using keep
  have field (i : ℕ) (lo : 104 ≤ i) (hi : i ≤ 108) : mz ((pub 0).val+i) = m ((pub 0).val+i) :=
    keep' _ (L.frameOutside i lo hi).1 (L.frameOutside i lo hi).2
  refine ⟨z,mz,by simpa only [packetCount,referenceWords_length] using r,?_,?_,known,keep'⟩
  · unfold Layout.loaded
    simp only [field 104 (by decide) (by decide),field 105 (by decide) (by decide),
      field 106 (by decide) (by decide),field 107 (by decide) (by decide),field 108 (by decide) (by decide)]
    exact h.outputFrame
  · simpa only [L.directory,payload_length] using (Words.append packet).2

/-- All geometrical words are obtained by native execution of the staged literal reader,
with no choices and a single gate scan for all result coordinates. -/
theorem staged_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (valid : validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ z mz, Exact pub mac staged s m [] (stagedTicks w u t.size o b) z mz ∧ Result m mz l base start t x := by
  obtain ⟨a,ma,pre,frame,refs,knows,keep⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  obtain ⟨z,run⟩ := table_runs pub mac a ma l base t x Fin.elim0 L.count L.width L.output frame
    L.frameFit refs knows fit L.temporary valid
  let ys := chunks t (Sum.elim x Fin.elim0)
  refine ⟨z,resultMemory ma l ys,?_,?_⟩
  · simpa only [staged,stagedTicks,L.count,L.width,List.nil_append] using pre.seq run
  · constructor
    · intro i
      exact (resultMemory_word ma l ys ⟨i.val,by simp [ys]⟩).trans
        (congrArg (word w) (chunk_value t _ i))
    · intro j hv hp ht hd
      exact (resultMemory_outside ma l ys j (by simpa [ys] using hd)
        (by simpa only [ys,chunks_flatten_length] using ht)).trans (keep j hv hp)

/-- A false validity bit admits no execution through the complete geometry stage.
The shared gate evaluator consumes zero private guesses on its unique returning path. -/
theorem staged_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (invalid : validBit t (Sum.elim x Fin.elim0) = false) {es z mz} :
    ¬ Runs pub mac staged s m es z mz := by
  obtain ⟨a,ma,⟨ds,pre,tr⟩,frame,refs,knows,_⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  intro r
  cases r with
  | atom atomic => cases atomic
  | seq first rest =>
    rename_i ds' z' m' fs
    obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := GeometryAdvicePrepare.stage) (by decide) pre first
      (tail := ds'.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact table_invalid_no_run pub mac _ _ l base t x Fin.elim0 L.output frame
      L.frameFit refs knows fit invalid rest

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExtendedFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExtendedFrame

open VPVNP VPVNP.BurstRAM
open DiagonalTallyBits

/-- Every addressed frame word receives its own decoded field. -/
theorem installed_at {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (i : Fin 81) : installed m frame fields (frame+31+i.val) = fields i := by
  have all := DiagonalResidueRAM.words_after_pack m (frame+31) (List.ofFn fields)
  exact (all ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩).trans (by simp only [List.getElem_ofFn])

/-- All addresses outside the new frame preserve their former contents. -/
theorem installed_outside {w : ℕ} (m : Memory w) (frame : ℕ) (fields : Fin 81 → Word w)
    (a : ℕ) (h : a < frame+31 ∨ frame+112 ≤ a) : installed m frame fields a = m a :=
  outputMemory_outside m _ a _ (by simpa [Nat.add_assoc] using h)

end RoutingISA.ExtendedFrame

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

private theorem plain_action (i : TeamRAM.Instr w S) (h : unsigned i = true)
    {a b vs t sign} (ha : i.action = some a) (ht : i.advance b vs = some (t,sign)) :
    a.extra = 0 ∧ sign = .plus := by
  cases i with
  | accept | reject | call => contradiction
  | localStep s z =>
    simp [TeamRAM.Instr.action] at ha
    subst a
    cases b <;> cases vs <;> try contradiction
    simp [TeamRAM.Instr.advance] at ht
    simp_all [unsigned, TeamTranscript.Action.extra]
  | choose f =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> cases vs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]
  | load | store =>
    simp [TeamRAM.Instr.action] at ha; subst a
    cases b <;> try contradiction
    cases vs with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> try contradiction
      simp [TeamRAM.Instr.advance] at ht
      simp [ht.2.symm,TeamTranscript.Action.extra]

private theorem plain_prefix {P : S → TeamRAM.Instr w S} (hp : ∀ s, unsigned (P s) = true)
    {s m es z mz} (r : NativePrefix P s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | @cons s m a bits t sign es z mz ha ht _ ih =>
    have hh := plain_action (P s) (hp s) ha ht
    simp [traceCost, VPVNP.RAMBuckets.cost,signedWeight,hh.1,hh.2,TeamRAM.Sign.value] at ih ⊢
    exact ⟨by rw [ih.1, Nat.add_comm],ih.2⟩

/-- Every ordinary signed-team program with only native opcodes uses one
ordinary tick per event and contributes sign plus on each returning path. -/
theorem plain_return {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (c : Code)
    (hc : ∀ pc, c.program.tag pc = .native) {s m es z mz} (r : Runs pub mac c s m es z mz) :
    traceCost es = es.length ∧ signedWeight es = 1 := by
  apply plain_prefix _ (at_last r)
  intro q
  simp only [TeamOpcode.Program.fetch,hc]
  split
  · cases ((c.program.base.code q.pc).resize w).runLogged pub q.logged <;> try rfl
    rename_i a
    cases a <;> rfl
  · rfl

variable {u v k : ℕ}

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointReads
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins
open Packing.Directory

section Image
variable {D : Packing.Directory.Layout} {start a w team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- The installed literal contains the serialized bit of either stripe at the true
processor index and remainder. This proof covers both copies using their actual
position relative to the two neighboring regions. -/
theorem JointImage.stripe_get (im : JointImage D start a boot geom bootBits geomBits strings team F) (first : Bool)
    (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) (i : Fin xs.length) :
    let p : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
    (F.literal p)[target.offset+i.val%target.width]? = some xs[i.val] := by
  intro p
  have hr := Nat.mod_lt i.val pos
  have idx : p.val*target.width+(target.offset+i.val%target.width-target.offset) = i.val := by
    dsimp only [p]
    rw [Nat.add_sub_cancel_left,Nat.mul_comm,Nat.div_add_mod]
  have inSlot := (show target.offset ≤ target.offset+i.val%target.width ∧
    target.offset+i.val%target.width < target.offset+target.width from ⟨by omega,by omega⟩)
  have bs := im.room.bootStart
  have be := im.room.bootEnd
  have ge := im.room.geomEnd
  have ranges : start ≤ target.offset ∧ target.offset+target.width ≤ D.literal-D.literal/2 := by
    cases first <;> simp only [Bool.false_eq_true,ite_false,ite_true] at pick <;> rw [pick.1] <;> omega
  have inHead : target.offset+i.val%target.width < D.literal-D.literal/2 := by omega
  rw [im.free p
    (by omega) (by omega), D.literalBit_head _ _ _ _ _ inHead]
  cases first with
  | false =>
    change target = geom ∧ xs = geomBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_right (by omega : ¬target.offset+i.val%target.width < target.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  | true =>
    change target = boot ∧ xs = bootBits at pick
    obtain ⟨rfl,rfl⟩ := pick
    simp only [jointHead,ite_eq_left (by omega : target.offset+i.val%target.width < geom.offset),
      ite_eq_left inSlot,idx,List.getElem?_eq_getElem i.isLt,Option.getD_some]

end Image

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
variable (fit : Fits P lib r w a R link n e)
variable (u : Fin (R+1)) (pin : Fin d → Bool) (ext : Exterior R r link → Bool) (ib hb sb : ℕ)

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdvicePipeline
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {u o b w : ℕ}

/-- All staged words are included in the distributed literal length. -/
theorem packet_length (base start : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ) :
    (packet (w := w) base start t src).length = GeometryOutput.packetCount u t.size o b := by
  simp [packet,payload_length,GeometryOutput.packetCount]

private theorem staged_input (pub : Arg → Word w) (m : Memory w) (f : BroadcastFrame) (a : Stripe)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout) (base start : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (space : a.Fits f w (pub 0).val) (h : PhysicalInput pub m f a L P l base start src t x) :
    GeometryOutput.Input pub (a.image f.stride m (a.words*w)) l base start a.dense src t x := by
  have field (j : ℕ) (hj : j ≤ 108) :
      a.image f.stride m (a.words*w) ((pub 0).val+j) = m ((pub 0).val+j) :=
    a.image_outside m (Or.inl (by have := space.afterFrame; omega))
  have hw : 0 < w := by
    by_contra! hw
    have he : w = 0 := by omega
    subst w
    have hn := space.denseFit
    have hb := space.afterFrame
    simp at hn
    omega
  constructor
  case packFrame =>
    unfold GeometryAdvicePrepare.frame98
    simp only [field 98 (by decide),field 99 (by decide),field 100 (by decide),field 101 (by decide)]
    exact h.pack
  case outputFrame =>
    unfold GeometryOutput.Layout.loaded
    simp only [field 104 (by decide),field 105 (by decide),field 106 (by decide),
      field 107 (by decide),field 108 (by decide)]
    exact h.output
  case bits =>
    have bits := a.dense_words P (packet base start t src) m h.literal space.positive
      (h.dimensions.2.1 ▸ space.literal) ((packet_length ..).trans h.count.symm)
      (h.dimensions.1 ▸ space.capacity) hw
    simpa only [h.dimensions.2.2,packet] using bits
  case sources =>
    exact fun i => (a.image_outside m (h.disjoint i)).trans (h.sources i)

set_option maxRecDepth 4000 in
/-- On a valid profile the native table produces the actual packed output words from the
original Boolean gate model. There are no private branch choices. The bound counts true
RAM ticks and the result includes every untouched memory position. -/
theorem reconstruct_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (valid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ cost w u t.size o b ∧
      es.flatMap TeamRAM.Event.choices = [] ∧
      GeometryOutput.Result (a.image f.stride m (a.words*w)) mz l base start t x := by
  obtain ⟨es,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  obtain ⟨z,mz,⟨fs,rs,tr⟩,result⟩ := GeometryOutput.staged_runs pub mac v _ l base start a.dense src t x
    layout (staged_input pub m f a L P l base start src t x space h) valid
  have actual := (plain_return GeometryOutput.staged (by decide) rs).1
  have used : es.flatMap TeamRAM.Event.choices = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    exact fun e he => (r.unsigned_events (by decide) e he).1
  refine ⟨_,z,mz,r.seq rs,?_,by simp only [List.flatMap_append,used,tr.2.1,List.nil_append],result⟩
  rw [show traceCost (es++fs) = traceCost es+traceCost fs from RAMBuckets.cost_append ..,actual,tr.1]
  exact Nat.add_le_add_right (h.count ▸ ct) _

/-- False validity prevents a return from every execution of the physical reconstruction
program, even when the caller supplies an arbitrary ambient choice tape. -/
theorem reconstruct_invalid (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (f : BroadcastFrame) (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b)
    (x : Fin u → Bool) (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val)
    (layout : GeometryOutput.Placement pub l base start a.dense src t)
    (h : PhysicalInput pub m f a L P l base start src t x)
    (invalid : GeometryOutput.validBit t (Sum.elim x Fin.elim0) = false)
    {es z mz} : ¬ Runs pub mac reconstruct s m es z mz := by
  obtain ⟨ds,v,r,ct⟩ := readStripe_runs a f pub mac s m h.broadcast h.stripe fit space
  intro run
  cases run with
  | atom hh _ _ => cases hh
  | seq first rest =>
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) r
    exact GeometryOutput.staged_invalid_no_run pub mac _ _ l base start a.dense src t x layout
      (staged_input pub m f a L P l base start src t x space h) invalid rest

end GeometryAdvice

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

/-- A single upper bound on the end sentinel suffices for every scalar address and
every separation premise of the native geometry reader. -/
theorem placement (pub : Arg → Word w) (fresh : ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (src : Fin u → ℕ)
    (frameRoom : (pub 0).val+112 ≤ fresh) (srcBefore : ∀ i, src i < fresh)
    (width : b ≤ w) (room : stop fresh u t.size o b w < 2^w) :
    GeometryOutput.Placement pub (output fresh u t.size o b w) fresh (packed fresh u t.size o b w)
      (dense fresh u t.size o b) src t := by
  unfold stop packed dense dest temp at room
  constructor
  case input =>
    constructor
    case sourceFit => intro i; have := srcBefore i; omega
    case sourceQuery => intro i; exact Or.inl (srcBefore i)
    case sourcePacked => intro i; left; have := srcBefore i; unfold packed dense dest temp; omega
    all_goals dsimp only [gateBase,packed,dense,dest,temp]; omega
  case output =>
    constructor
    case width => exact width
    all_goals dsimp only [output,packed,dense,dest,temp] at *; unfold GeometryOutput.packetCount at *; omega
  case count | width | directory => rfl
  case temporary => exact Or.inr (by simp [gateBase,output,temp])
  case frameFit => omega
  case frameOutside =>
    intro i lo hi
    exact ⟨Or.inl (by omega),Or.inl (by unfold packed dense dest temp; omega)⟩

/-- The deinterleaver's allocation and the geometry input-list source ranges fit at
the same end sentinel. No scratch word overlaps any profile bit below `fresh`. -/
theorem stripe_fits (pub : Arg → Word w) (fresh off ell : ℕ) (f : BroadcastFrame)
    (t : Table (Fin u ⊕ Fin 0) o b) (frameRoom : (pub 0).val+112 ≤ fresh)
    (ellPos : 0 < ell) (literalRoom : off+ell ≤ f.literal)
    (capacity : GeometryOutput.packetCount u t.size o b*w ≤ f.processors*ell)
    (room : stop fresh u t.size o b w < 2^w) :
    (stripe fresh u t.size o b off ell).Fits f w (pub 0).val := by
  refine ⟨ellPos,literalRoom,capacity,?_,?_⟩
  all_goals dsimp only [stripe,stop,packed,dense,dest,temp] at *; omega

private theorem atField (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (j : ℕ) (hj : 31 ≤ j) (ht : j ≤ 111) :
    ExtendedFrame.installed m (pub 0).val fs ((pub 0).val+j) = fs ⟨j-31,by omega⟩ := by
  simpa only [Nat.add_assoc,Nat.add_sub_of_le hj] using
    ExtendedFrame.installed_at m (pub 0).val fs (⟨j-31,by omega⟩ : Fin 81)

/-- The exact memory image of the 81-word native frame installer supplies every
geometry-stage operand with its intended value. -/
theorem installed (m : Memory w) (pub : Arg → Word w) (old : Fin 81 → Word w)
    (fresh u k o b off ell : ℕ) (ho : off < 2^w) (he : ell < 2^w)
    (room : stop fresh u k o b w < 2^w) :
    let a := stripe fresh u k o b off ell
    let m' := ExtendedFrame.installed m (pub 0).val (fields old fresh u k o b off ell)
    a.At w (readings pub) (readings m') ∧
      GeometryAdvicePrepare.frame98 pub m' a.dense (packed fresh u k o b w) a.words ∧
      (output fresh u k o b w).loaded pub m' := by
  have hw : w < 2^w := Nat.lt_pow_self (by decide)
  have hcount : GeometryOutput.packetCount u k o b < 2^w := by unfold stop at room; omega
  have hd : dense fresh u k o b < 2^w := by unfold stop packed at room; omega
  let fs := fields old fresh u k o b off ell
  have field (j : ℕ) (lo : 31 ≤ j) (hi : j ≤ 111) := atField m pub fs j lo hi
  dsimp only
  change (stripe fresh u k o b off ell).At w (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) ∧ _
  simp (config := {decide := true}) [Stripe.At,stripe,frameField,readings,GeometryAdvicePrepare.frame98,
    GeometryOutput.Layout.loaded,field,fs,fields,word_val _ off ho,word_val _ ell he,
    word_val _ _ hd,word_val _ _ hcount,word_val _ _ hw]

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionJointInstall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open RoutingISA RoutingISA.Pins

variable {D : Packing.Directory.Layout} {start a team : ℕ} {boot geom : GeometryAdvice.Stripe}
    {bootBits geomBits : List Bool} {strings : Fin D.entries → Fin D.description → Bool}
    {L : Pins.Layout} {F : Pins.ProcessorFields L}

/-- Installing the requested serialized public payload over the jointly constructed
processor fields recovers exactly the existing physical fields, including the other
stripe, the common program prefix and all private tail words. -/
theorem JointImage.stripe_install_eq (im : JointImage D start a boot geom bootBits geomBits strings team F)
    (first : Bool) (target : GeometryAdvice.Stripe) (xs : List Bool)
    (pick : if first then target = boot ∧ xs = bootBits else target = geom ∧ xs = geomBits)
    (pos : 0 < target.width) (cap : xs.length ≤ L.processors*target.width) :
    target.install F xs = F := by
  have keep (p : Fin L.processors) : target.literal xs p.val (F.literal p) = F.literal p := by
    apply List.ext_getElem
    · exact target.literal_length ..
    · intro j _ hj
      simp only [GeometryAdvice.Stripe.literal,List.getElem_ofFn]
      split
      next hit =>
        let t := j-target.offset
        have ht : t < target.width := by dsimp only [t]; omega
        let i : Fin xs.length := ⟨p.val*target.width+t, hit.2.2⟩
        have hp : i.val/target.width = p.val := by
          simp only [i,Nat.mul_comm p.val target.width,Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero]
        have hj' : target.offset+i.val%target.width = j := by
          dsimp only [i]
          rw [Nat.mul_comm p.val target.width,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ht]
          dsimp only [t]; omega
        let p' : Fin L.processors := ⟨i.val/target.width,(Nat.div_lt_iff_lt_mul pos).mpr (i.isLt.trans_le cap)⟩
        have eq : p' = p := Fin.ext hp
        have read := im.stripe_get first target xs pick pos cap i
        change (F.literal p')[target.offset+i.val%target.width]? = some xs[i.val] at read
        rw [eq,hj',List.getElem?_eq_getElem hj,Option.some_inj] at read
        exact read.symm
      next => rfl
  cases F
  unfold GeometryAdvice.Stripe.install
  congr 1
  exact funext keep

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceAllocatedInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {w u o b : ℕ}

/-- Initializing the extended frame preserves all seven core broadcast fields. -/
theorem broadcast_installed (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m)) :
    f.At (readings pub) (readings (ExtendedFrame.installed m (pub 0).val fs)) := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (ExtendedFrame.installed_outside m _ fs _ (Or.inl (Nat.add_lt_add_left hi _)))
  simpa only [BroadcastFrame.At,field 0 (by decide),field 1 (by decide),field 2 (by decide),
    field 3 (by decide),field 4 (by decide),field 5 (by decide),field 25 (by decide)] using frame

/-- Placing the advised packet in physical processor literals and installing the fixed
extended frame produces the entire input to the placement circuit. All valuation, packed
descriptor, gather, and output banks can contain arbitrary scratch on entry. -/
theorem physicalInput (pub : Arg → Word w) (m : Memory w) (old : Fin 81 → Word w)
    (fresh off ell : ℕ) (f : BroadcastFrame) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (dims : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (srcBefore : ∀ i, src i < fresh)
    (srcClear : ∀ i, src i < (pub 0).val+31 ∨ (pub 0).val+112 ≤ src i)
    (source : ∀ i, m (src i) = wordBit w (x i))
    (ho : off < 2^w) (he : ell < 2^w) (room : stop fresh u t.size o b w < 2^w) :
    let a := stripe fresh u t.size o b off ell
    let start := packed fresh u t.size o b w
    let l := output fresh u t.size o b w
    let fs := fields old fresh u t.size o b off ell
    let pins := a.install P (serialized (packet (w := w) fresh start t src))
    pins.ContainsInput m →
      PhysicalInput pub (ExtendedFrame.installed m (pub 0).val fs) f a L P l fresh start src t x := by
  intro a start l fs pins h
  obtain ⟨st,hpack,hoFrame⟩ := installed m pub old fresh u t.size o b off ell ho he room
  refine ⟨dims,?_,broadcast_installed m pub fs f frame,st,rfl,hpack,hoFrame,?_,?_⟩
  · intro j hj
    change j < pins.header.length at hj
    rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2] at hj
    exact (ExtendedFrame.installed_outside m _ fs _ (Or.inl (by have := fit.input; omega))).trans
      (h j (by rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2]; exact hj))
  · intro i
    exact (ExtendedFrame.installed_outside m _ fs _ (srcClear i)).trans (source i)
  · intro i
    left
    change src i < dense fresh u t.size o b
    unfold dense dest temp
    have := srcBefore i
    omega

end GeometryAdvice.Allocation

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

/-- The profile precedes every declaration and subtotal word. The returned machine word
is exactly the Boolean field bit at the specified offset, also when the machine width is zero. -/
theorem profile_word_at {m : Memory w} {base tallyBits : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (evaluation (List.ofFn profile ++ declarations) tallyBits claims))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat := by
  have tail := FlatAt.right (xs := [true])
    (ys := (List.ofFn profile ++ declarations) ++ (DiagonalTallyRAM.broadcast tallyBits claims).flatten) copy
  have bank : FlatAt m (base+1) (List.ofFn profile) := tail.left.left
  have hi : i.val < (List.ofFn profile).length := by simp
  have h := bank ⟨i.val,hi⟩
  change m (base+1+i.val) = word w (List.ofFn profile)[i.val].toNat at h
  simpa only [List.getElem_ofFn] using h

/-- Optional zero padding of the common physical header leaves each profile read at
the same absolute address. -/
theorem profile_word_at_padded {m : Memory w} {base tallyBits extra : ℕ} (profile : Fin reserve → Bool)
    (declarations : List Bool) (claims : Fin R → Fin d → ℕ)
    (copy : FlatAt m base (padded (evaluation (List.ofFn profile ++ declarations) tallyBits claims) extra))
    (i : Fin reserve) : m (base+1+i.val) = word w (profile i).toNat :=
  profile_word_at profile declarations claims copy.left i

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

private theorem installed_resident {w : ℕ} (m : Memory w) (base : ℕ) (fs : Fin 81 → Word w)
    (fields : ∀ i, m (base+31+i.val) = fs i) : ExtendedFrame.installed m base fs = m := by
  funext addr
  by_cases h : base+31 ≤ addr ∧ addr < base+112
  · let i : Fin 81 := ⟨addr-(base+31),by omega⟩
    have eq : base+31+i.val = addr := by dsimp [i]; omega
    rw [← eq,ExtendedFrame.installed_at,fields]
  · exact ExtendedFrame.installed_outside m base fs addr (by omega)

/-- The ordinary boot layout and the public stripe reader use the same physical processor
count, literal width, and distance between successive processors. -/
theorem packet_dimensions {L : Pins.Layout} {f : BroadcastFrame} {A : AdviceLayout} {k w : ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A k w pub mem) :
    L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride := by
  obtain ⟨_,teams,procs,literal,link,_,_⟩ := h.broadcast
  refine ⟨h.pins.processors.symm.trans procs,h.pins.literal.symm.trans literal,?_⟩
  rw [Pins.Layout.stride,Pins.Layout.offset,← h.pins.literal,literal,← h.pins.teams,teams,← h.pins.link,link,
    BroadcastFrame.stride]; omega

/-- The copied evaluation prefix and jointly programmed literal supply all the native
geometry inputs on their actual addresses. The geometry can use arbitrary initialized
or uninitialized values in all of its scratch regions. -/
theorem profile_geometry_input {w reserve o b d teams tallyDim : ℕ} {L : Pins.Layout}
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (m : Memory w) (word : Fin reserve → Bool)
    (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (fit : f.Fits w (pub 0).val) :
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let dest := Allocation.output fresh reserve t.size o b w
    let packed := Allocation.packed fresh reserve t.size o b w
    let src := profileSources (reserve := reserve) f
    let bits := serialized (packet (w := w) fresh packed t src)
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
    st.Fits f w (pub 0).val ∧ GeometryOutput.Placement pub dest fresh packed st.dense src t ∧
      PhysicalInput pub m f st L P dest fresh packed src t word := by
  intro st dest packed src bits fs image ext past before width positive literal cap room
  have dims := packet_dimensions post.frame
  have clear (i : Fin reserve) : (pub 0).val+112 ≤ src i := by change _ ≤ f.dst+1+i.val; omega
  have srcBefore (i : Fin reserve) : src i < fresh := by have := i.isLt; change f.dst+1+i.val < _; omega
  have frame : (pub 0).val+112 ≤ fresh := by omega
  have stripe := Allocation.stripe_fits pub fresh off ell f t frame positive literal cap room
  have place := Allocation.placement pub fresh t src frame srcBefore width room
  have keep := image.stripe_install_eq false st bits (by simp) positive (by
    dsimp only [bits]; rw [serialized_length,packet_length,dims.1]; exact cap)
  have fields (i : Fin 81) : m ((pub 0).val+31+i.val) = fs i := (post.extension i).trans (congrFun ext i)
  have fixed := installed_resident m (pub 0).val fs fields
  have litword : f.literal < 2^w := post.frame.broadcast.2.2.2.1 ▸ (m ((pub 0).val+3)).isLt
  have read (i : Fin reserve) : m (src i) = wordBit w (word i) :=
    profile_word_at_padded word declarations claims post.header i
  have h := Allocation.physicalInput pub m old fresh off ell f L P src t word dims post.frame.broadcast fit
    srcBefore (fun i => Or.inr (clear i)) read (by omega) (by omega) room
  have input : (st.install P bits).ContainsInput m := keep.symm ▸ post.input
  exact ⟨stripe,place,fixed ▸ h input⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryGeometryPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA GeometryAdvice DiagonalResidueRAM
open RoutingISA.Evaluator

variable {w k o : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {mem : Memory w}

private theorem GeometryReturn.eq_return {fresh dest clock : ℕ} {out : Fin o → ℕ} {es after result}
    (h : GeometryReturn pub mac bank mem fresh dest clock out es after result)
    (y : Returns reconstruct pub mac bank mem) : y.val = (es,after,result) := by
  have he : y.val.1 = es := ((h.unique _ _).mp y.property.execute).1
  obtain ⟨_,hr,hm⟩ := y.property.eq_of_shared_events h.run (tail := []) (tail' := []) (by simpa using he)
  exact Prod.ext he (Prod.ext hr hm)

/-- Complete chronological equivalence through the pin-preparation and geometry stages, with
bit choices preserved and the unchanged-lower-memory property measured relative to the pin
memory for the same real private choice. -/
theorem pinGeometry_paths (pins : (Fin k → Bool) ≃ Pins.Return pub mac bank mem)
    (ok : Prop) (fresh dest pinTime clock : ℕ) (out : Fin o → ℕ)
    (steps : ∀ g, let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinTime ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh dest clock out es after result)) :
    (Nonempty (Returns pinGeometry pub mac bank mem) ↔ ok) ∧
      (ok → ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a) := by
  classical
  let split := seqReturnEquiv preparePins reconstruct pub mac bank mem
  have accepted (y : Returns pinGeometry pub mac bank mem) : ok := by
    let z := split.symm y
    let g := pins.symm z.1
    have eq : pins g = z.1 := pins.apply_symm_apply _
    have test := (steps g).2.2.1
    rw [eq] at test
    exact test.mp ⟨z.2.val.1,_,z.2.property.execute⟩
  have build (pass : ok) : ∃ E : (Fin k → Bool) ≃ Returns pinGeometry pub mac bank mem, ∀ g,
        (E g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost (E g).val.1 ≤ pinTime+clock ∧
        signedWeight (E g).val.1 = 1 ∧ (∀ i, readings (E g).val.2.2 (dest+i.val) = out i) ∧
        ∀ a < fresh, (E g).val.2.2 a = (pins g).val.2.2 a := by
    choose es b m h using fun g => (steps g).2.2.2 pass
    let extend (g : Fin k → Bool) : Returns pinGeometry pub mac bank mem :=
      split ⟨pins g,⟨(es g,b g,m g),(h g).run⟩⟩
    have inj : Function.Injective extend := by
      intro g j eq
      apply pins.injective
      exact congrArg Sigma.fst (split.injective eq)
    have sur : Function.Surjective extend := by
      intro y
      obtain ⟨⟨p,y'⟩,rfl⟩ := split.surjective y
      obtain ⟨g,rfl⟩ := pins.surjective p
      exact ⟨g,congrArg (fun u => split ⟨pins g,u⟩) (Subtype.ext ((h g).eq_return y').symm)⟩
    refine ⟨Equiv.ofBijective extend ⟨inj,sur⟩,fun g => ?_⟩
    have effect := (h g).effects
    have pp := Pins.preparePins_positive (pins g).property
    have plus : signedWeight (pins g).val.1 = 1 := by
      apply List.prod_eq_one
      simp only [List.mem_map]
      rintro _ ⟨a,ha,rfl⟩; simp [pp a ha,TeamRAM.Sign.value]
    change ((pins g).val.1++es g).flatMap TeamRAM.Event.choices = _ ∧ traceCost ((pins g).val.1++es g) ≤ _ ∧
      signedWeight ((pins g).val.1++es g) = 1 ∧ _
    rw [List.flatMap_append,(steps g).1,effect.2.2,List.append_nil,show traceCost ((pins g).val.1++es g) = _ from VPVNP.RAMBuckets.cost_append ..]
    refine ⟨rfl,Nat.add_le_add (steps g).2.1 (h g).time,?_,(h g).words,(h g).preserved⟩
    simpa only [signedWeight,List.map_append,List.prod_append,one_mul] using congrArg₂ (·*·) plus effect.2.1
  exact ⟨⟨fun ⟨y⟩ => accepted y,fun pass => ⟨(build pass).choose (fun _ => false)⟩⟩,build⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryReservedExecute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork DiagonalResidueRAM

variable {reserve o b w : ℕ}

set_option maxRecDepth 4000 in
/-- Read the true jointly installed table, return exactly its rows, and preserve
all lower input banks. Rejected profiles have no returning path. -/
theorem checked_profile_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b) (P : Pins.ProcessorFields L)
    (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w)
    (alloc : ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ((∃ es guesses, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ m guesses = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac bank m fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  let st := Allocation.stripe fresh reserve t.size o b off ell
  let l := Allocation.output fresh reserve t.size o b w
  let packed := Allocation.packed fresh reserve t.size o b w
  let src := profileSources (reserve := reserve) f
  obtain ⟨space,place,input⟩ := profile_geometry_input P f A rp pub m word declarations tally extra claims post
    D head free team boot bootBits strings t fresh off ell old alloc.broadcast alloc.image alloc.extension
    alloc.headerAfter alloc.profileEnd alloc.width alloc.positive alloc.literal alloc.capacity alloc.stop
  have valid := reconstruct_runs pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  have bad := @reconstruct_invalid _ _ _ _ pub mac bank m f st L P l fresh packed src t word alloc.broadcast space place input
  intro ok
  constructor
  · constructor
    · rintro ⟨es,bs,h⟩
      by_contra invalid
      have no : GeometryOutput.validBit t (Sum.elim word Fin.elim0)=false := Bool.eq_false_iff.mpr invalid
      obtain ⟨⟨z,mz,r⟩,_⟩ := (Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)).mp h
      exact bad no r
    · intro good
      obtain ⟨es,z,mz,run,_,_,_⟩ := valid good
      exact ⟨es,_,run.execute⟩
  · intro good
    obtain ⟨es,z,mz,run,time,choices,image⟩ := valid good
    have plain := plain_return reconstruct (by decide) run
    refine ⟨es,z,mz,run,?_,?_,?_,⟨plain.1,plain.2,choices⟩,?_⟩
    · simpa only [cost,GeometryOutput.stagedTicks,GeometryOutput.packetCount,
        GeometryAdviceRate.ticks,GeometryAdviceRate.packetWords,Nat.add_assoc] using time
    · intro i
      exact (congrArg Fin.val (image.words i)).trans (word_val w _ ((ParseBatchSort.value_lt _).trans_le
        (Nat.pow_le_pow_right (by decide) alloc.width)))
    · intro a below
      have low : a<l.temp ∧ a<l.dest ∧ a<packed ∧ a<st.dense := by
        dsimp [l,packed,st,Allocation.output,Allocation.packed,Allocation.dense,Allocation.dest,Allocation.temp,Allocation.stripe]
        omega
      exact (image.outside a (Or.inl below) (Or.inl low.2.2.1) (Or.inl low.1) (Or.inl low.2.1)).trans
        (st.image_outside m (Or.inl low.2.2.2))
    · intro bs fs
      rw [Code.execute_iff_runs (by decide : reconstruct.withoutAccept=true)]
      constructor
      · rintro ⟨⟨_,_,other⟩,order⟩
        obtain ⟨rfl,_,_⟩ := unique_returns (c:=reconstruct) (by decide) run other
          (tail:=fs.flatMap TeamRAM.Event.choices) (tail':=[]) (by rw [choices]; simp)
        exact ⟨rfl,order.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨z,mz,run⟩,rfl⟩

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active : ℕ}
    (hist : Frame (σ ⊕ S) (V ⊕ Unit)) (ord : S ≃ Fin active) (fit : active≤reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryReservedPaths
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader GeometryAdvice GeometryFrameEncoding
open VerifierNetwork RoutingISA.Evaluator

variable {reserve o b w : ℕ}

/-- Every actual substituted pin return runs the explicitly supplied geometry
table on the copied public broadcast. -/
theorem pin_geometry_table_runs {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0) = true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ∃ pins : (Fin L.guessWidth → Bool) ≃ Pins.Return pub mac bank m,
    (∀ g, (pins g).val.2.2 = Pins.preparedMemory L (Pins.extendGuess g) m L.count) ∧ ∀ g,
      let h := pins g
      h.val.1.flatMap TeamRAM.Event.choices = List.ofFn g ∧ traceCost h.val.1 ≤ pinSetup.slots + 17*L.count+1 ∧
      ((∃ es choices, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,h.val.2.1⟩ h.val.2.2 choices = some es) ↔ ok) ∧
      (ok → ∃ es after result, GeometryReturn pub mac h.val.2.1 h.val.2.2 fresh (Allocation.dest fresh reserve t.size o b)
        (GeometryAdviceRate.ticks t.size reserve o b w) (nativeTableWords t word) es after result) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨dims,lit,stride⟩ := packet_dimensions post.frame
  have ff := alloc.broadcast
  have fs := ff.frame
  have fe := ff.out
  have fn := ff.input
  have nt := ff.three
  have hp := ff.procs
  have hstr : L.stride < 2^w := by rw [stride]; have := Nat.le_mul_of_pos_left f.stride hp; omega
  have ht : 0 < L.teams := by
    have he := post.frame.pins.teams.symm.trans post.frame.broadcast.2.1; omega
  have hc : L.count < 2^w := by
    change L.processors*L.literal < 2^w
    have lb : f.literal ≤ f.stride := by unfold BroadcastFrame.stride; omega
    rw [dims,lit]; exact (Nat.mul_le_mul_left _ lb).trans_lt (by omega)
  obtain ⟨pins,eff⟩ := Pins.preparePins_exact L pub mac m bank post.frame.pins (by change (pub 0).val+24 < _; omega)
    ht hstr hc width loops
  refine ⟨pins,fun g => (eff g).2.2.2.2,fun g => ?_⟩
  have h := eff g
  have copied := post.prepared (Pins.extendGuess g) ci cf ch
  rw [← h.2.2.2.2] at copied
  have run := checked_profile_table_runs t P f A rp pub mac (pins g).val.2.1 (pins g).val.2.2
    word declarations tally extra claims copied D head free team boot bootBits strings fresh off ell old alloc
  exact ⟨h.1,h.2.1,run⟩

/-- Read the explicitly supplied table through the complete native pin and
geometry path, with its actual private choices and lower-memory image. -/
theorem profile_paths_table {d teams tallyDim : ℕ} {L : Pins.Layout}
    (t : Table (Fin reserve ⊕ Fin 0) o b)
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : Bank w) (m : Memory w)
    (word : Fin reserve → Bool) (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (fresh off ell : ℕ) (old : Fin 81 → Word w) :
    let ok := GeometryOutput.validBit t (Sum.elim word Fin.elim0)=true
    ProfileAllocation P f rp pub D head free team boot bootBits strings t fresh off ell old →
    PinClear L 0 P.header.length → PinClear L (pub 0).val 112 →
    PinClear L f.dst (padded (evaluation (List.ofFn word++declarations) tally claims) extra).length →
    L.width ≤ L.count → Pins.LoopFits w L →
    ProfilePaths pinGeometry L.guessWidth pub mac bank m ok
      ((pinSetup.slots+17*L.count+1)+GeometryAdviceRate.ticks t.size reserve o b w)
      (Allocation.dest fresh reserve t.size o b) (nativeTableWords t word)
      (fun g after => ∀ i < fresh, after i = Pins.preparedMemory L (Pins.extendGuess g) m L.count i) := by
  intro ok alloc ci cf ch width loops
  obtain ⟨pins,pinMem,run₀⟩ := pin_geometry_table_runs t P f A rp pub mac bank m word declarations tally extra
    claims post D head free team boot bootBits strings fresh off ell old alloc ci cf ch width loops
  obtain ⟨accept,paths⟩ := pinGeometry_paths pins ok fresh (Allocation.dest fresh reserve t.size o b)
    (pinSetup.slots+17*L.count+1) (GeometryAdviceRate.ticks t.size reserve o b w)
    (nativeTableWords t word) run₀
  refine ⟨accept,fun valid => ?_,fun z g zg => ?_⟩
  · obtain ⟨E,hE⟩ := paths valid
    exact ⟨E,fun g => ⟨(hE g).1,(hE g).2.1,(hE g).2.2.1,(hE g).2.2.2.1⟩⟩
  · obtain ⟨E,hE⟩ := paths (accept.mp ⟨z⟩)
    obtain ⟨b,rfl⟩ := E.surjective z
    obtain rfl : b = g := List.ofFn_injective ((hE b).1.symm.trans zg)
    exact fun i hi => ((hE b).2.2.2.2 i hi).trans (congrFun (pinMem b) i)

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b w : ℕ}

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.PackedHistoryCircuit.profile_paths_table := @OAI.Computability.BorderVNP.PackedHistoryCircuit.profile_paths_table

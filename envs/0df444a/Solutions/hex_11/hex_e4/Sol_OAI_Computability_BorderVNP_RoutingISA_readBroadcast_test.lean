-- Prove2me | solution 1 for OAI.Computability.BorderVNP.RoutingISA.readBroadcast_test
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:34:28.06984+00:00
-- url     : https://prove2.me/submissions/220b15e3-4ca7-4d02-bd75-90ed1c2a7fbb

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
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
-- OAI.Computability.BorderVNP.RoutingISAAddress
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The processor and offset are the quotient and remainder in a nonempty block.
The address stays inside the exterior part of this processor's input. -/
theorem physicalBitAddress_bounds {team teams literal link partner pos processors : ℕ}
    (ht : team < teams) (hp : partner < teams) (hd : partner ≠ team) (hl : 0 < link)
    (hpos : pos < processors*link) :
    let stride := 2*literal + (teams-1)*link
    pos/link < processors ∧ pos/link*stride + literal ≤ physicalBitAddress team teams literal link partner pos ∧
    physicalBitAddress team teams literal link partner pos < pos/link*stride + literal + (teams-1)*link := by
  have hrank : (if partner < team then partner else partner-1) < teams-1 := by split <;> omega
  have hr := Nat.mod_lt pos hl
  have hh := Nat.mul_le_mul_right link (Nat.succ_le_of_lt hrank)
  rw [Nat.succ_mul] at hh
  dsimp only [physicalBitAddress]
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr hpos, by omega, by omega⟩

end RoutingISA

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

/-- Symbolic calculation at the output of the physical-address fragment. -/
theorem physicalAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    physicalAddress.evalNat pub mem s 48 =
      physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
        (frameField pub mem 3) (frameField pub mem 4) (s 30) (s 31) := by
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, readFrameFixed, Code.evalNat,
      addressOp, physicalBitAddress, side, Nat.mul_comm, Nat.add_comm]

variable {w : ℕ}

private theorem addressRun_of_eval {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {c : Code} {result : ℕ}
    (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) (hc : c.protects 30 = true)
    (value : c.evalNat (readings pub) (readings m) (readings s) 48 = result) :
    AddressRun pub macros m s c result := by
  obtain ⟨es,t,run,cost,agree⟩ := c.runReadOnly pub macros m s safe
  exact ⟨es,t,run,cost,(congrFun agree 48).trans value,
    fun i hi => Fin.ext ((congrFun agree i).trans (c.evalNat_protected _ _ _ hc i hi)),run.execute⟩

/-- Native physical address computation returns the literal–exterior–pin layout address. -/
theorem physicalAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s physicalAddress
      (physicalBitAddress (field 0) (field 1) (field 3) (field 4) (s 30).val (s 31).val) :=
  addressRun_of_eval safe (by decide) (physicalAddress_evalNat ..)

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

-- OAI.Computability.BorderVNP.RoutingISALoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Any returned history of a loop preserves every invariant preserved by
successful body executions and leaves its actual guard false. -/
theorem Runs.while_invariant {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : Bank w → Memory w → Prop)
    (step : ∀ {s m es t mt}, Inv s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv t mt)
    (same : c = .whileLt cursor bound body) (init : Inv s m) :
    Inv t mt ∧ ¬ t cursor < t bound := by
  induction run with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone guard => cases same; exact ⟨init,guard⟩
  | whileStep guard first loop ih₁ ih₂ =>
    cases same
    exact ih₂ rfl (step init guard first)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

private theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Every physical read is the actual word in the selected processor input.
The destination is the only low register that changes. -/
theorem readPhysical_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (partner position dst : Reg) (hj : position.val < 30)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (realTeam : (s partner).val < f.teams) (other : (s partner).val ≠ f.team)
    (inBlock : (s position).val < f.capacity) :
    ∃ es t, Runs pub macros (readPhysical partner position dst) s m es t m ∧
      traceCost es ≤ (readPhysical partner position dst).slots ∧
      ∀ k : Reg, k.val < 30 → t k = if k = dst then m (f.addr (s partner).val (s position).val) else s k := by
  let a : Bank w := Function.update s 30 (s partner)
  let b : Bank w := Function.update a 31 (a position)
  have hpos : a position = s position := Function.update_of_ne (by
    intro he
    rw [he] at hj
    contradiction) ..
  have bx : (b 30).val = (s partner).val := by simp [b,a,Function.update]
  have bj : (b 31).val = (s position).val := by simp [b,hpos]
  obtain ⟨hteam,hcount,_,hlit,hlink,_,_⟩ := image
  have input := f.addr_lt_input fit realTeam other inBlock
  have hs : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings b) := by
    apply physicalAddress_safe
    · change (pub 0).val+4 < _
      have := fit.frame; have := fit.out; omega
    · rw [hcount]; exact zero_lt_two.trans fit.three
    · rw [hlink]; exact fit.width
    · change (b 30).val ≠ _
      rwa [bx,hteam]
    · rw [hcount,hlink,hlit]
      change f.stride < 2^w
      exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ fit.procs).trans fit.input) (pub 0).isLt
    · rw [hteam,hcount,hlit,hlink]
      change f.addr (b 30).val (b 31).val < 2^w
      rw [bx,bj]
      exact input.trans_le (fit.input.trans (pub 0).isLt.le)
  obtain ⟨es,t,run,cost,addr,bank,_⟩ := physicalAddress_run pub macros m b hs
  change (t 48).val = physicalBitAddress _ _ _ _ _ _ at addr
  rw [hteam,hcount,hlit,hlink,bx,bj] at addr
  change (t 48).val = f.addr (s partner).val (s position).val at addr
  have x : Runs pub macros (.copy 30 partner) s m [tick w] a m := Runs.localStep m rfl rfl
  have y : Runs pub macros (.copy 31 position) a m [tick w] b m := Runs.localStep m rfl rfl
  let z := Function.update t dst (m (t 48).val)
  refine ⟨_,z,x.seq (y.seq (run.seq (Runs.load pub macros dst 48 t m))),?_,?_⟩
  · change 1 + (1 + traceCost (es ++ [_])) ≤ 1 + (1 + (physicalAddress.slots+1))
    rw [show traceCost (es++[_]) = traceCost es+1 from VPVNP.RAMBuckets.cost_append ..]
    omega
  · intro k hk
    have h30 : k ≠ 30 := by intro he; rw [he] at hk; contradiction
    have h31 : k ≠ 31 := by intro he; rw [he] at hk; contradiction
    by_cases hd : k = dst
    · simp [z,hd,addr]
    · rw [ite_eq_right hd, show z k = t k from Function.update_of_ne hd .., bank k hk]
      simp [b,a,h30,h31]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCopy
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem copied_zero (f : BroadcastFrame) (m : ℕ → ℕ) : f.copied m 0 = m := by
  funext a
  simp [BroadcastFrame.copied]

private theorem copied_next_C130 (f : BroadcastFrame) (m : ℕ → ℕ) (i : ℕ) :
    Function.update (f.copied m i) (f.dst+i) (m (f.addr f.partner i)) = f.copied m (i+1) := by
  funext a
  by_cases h : a = f.dst+i
  · subst a; simp [BroadcastFrame.copied]
  · rw [Function.update_of_ne h]
    unfold BroadcastFrame.copied
    split_ifs with h₁ h₂ <;> first | rfl | omega

/-- Original physical words and frame fields precede the output copy. -/
theorem BroadcastFrame.copied_before (f : BroadcastFrame) (m : ℕ → ℕ) (count addr : ℕ)
    (h : addr < f.dst) : f.copied m count addr = m addr := by
  simp [copied,not_le.mpr h]

/-- Every copied bit equals the reference physical bit at the same offset. -/
theorem BroadcastFrame.copied_at (f : BroadcastFrame) (m : ℕ → ℕ) {i count : ℕ}
    (hi : i < count) : f.copied m count (f.dst+i) = m (f.addr f.partner i) := by
  simp [copied, hi]

/-- Writing the header copy never changes any of the seven header-control fields. -/
theorem BroadcastFrame.copied_image (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {m : ℕ → ℕ}
    (fit : f.Fits w (pub 0)) (image : f.At pub m) (count : ℕ) : f.At pub (f.copied m count) := by
  have before (j : ℕ) (hj : j ≤ 25) :
      frameField pub (f.copied m count) j = frameField pub m j :=
    f.copied_before m count (pub 0+j) (by have := fit.frame; omega)
  simp only [At, before 0 (by decide), before 1 (by decide), before 2 (by decide), before 3 (by decide), before 4 (by decide), before 5 (by decide), before 25 (by decide)]
  exact image

private theorem copyHeaderBit_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (original : ℕ → ℕ) (bits : f.ReferenceBits original)
    (image : f.At (readings pub) original) (fit : f.Fits w (pub 0).val)
    (i : ℕ) (hi : i < f.header) (s : Bank w) (m : Memory w)
    (inv : CopyAt f original i (.ofWords s m)) :
    BoundedRun pub macros copyHeaderBit s m copyHeaderBit.slots (CopyAt f original (i+1)) := by
  obtain ⟨stable, cursor, memEq⟩ := inv
  change f.Stable (readings s) at stable
  change (s 10).val = i at cursor
  change readings m = f.copied original i at memEq
  have fm : f.At (readings pub) (readings m) := memEq ▸ f.copied_image fit image i
  have partner : (s 8).val = f.partner := stable.2.2.2.2.2.2.2.2.1
  obtain ⟨other,good⟩ := f.partner_spec fit.three
  obtain ⟨es,t,read,cost,hr⟩ := readPhysical_run f pub macros s m 8 10 12 (by decide) fm fit
    (partner ▸ good) (partner ▸ other) (cursor ▸ hi.trans_le fit.cap)
  have before : f.addr f.partner i < f.dst :=
    (f.addr_lt_input fit good other (hi.trans_le fit.cap)).trans_le
      (fit.input.trans (by have := fit.frame; omega))
  have h12 : (t 12).val = original (f.addr f.partner i) := by
    have e := congrArg Fin.val (hr 12 (by decide))
    simpa [readings,partner,cursor,← show readings m (f.addr f.partner i) =
      original (f.addr f.partner i) by rw [memEq, f.copied_before original i _ before]] using e
  have low (k : Reg) (hk : k.val < 30) (hne : k ≠ 12) : readings t k = readings s k :=
    congrArg Fin.val (by simpa [hne] using hr k hk)
  have st : f.Stable (readings t) := by
    simp only [BroadcastFrame.Stable, low 0 (by decide) (by decide), low 1 (by decide) (by decide), low 2 (by decide) (by decide), low 3 (by decide) (by decide), low 4 (by decide) (by decide), low 5 (by decide) (by decide), low 6 (by decide) (by decide), low 7 (by decide) (by decide), low 8 (by decide) (by decide), low 9 (by decide) (by decide), low 14 (by decide) (by decide)]
    exact stable
  have t10 : readings t 10 = i := (low 10 (by decide) (by decide)).trans cursor
  have t12 : readings t 12 = original (f.addr f.partner i) := h12
  have ⟨_,one,_,_,_,_,_,_,_,dest,two⟩ := st
  have inRange := bits i hi
  have hsafe : saveHeaderBit.fixedSafe w (readings pub) (.ofWords t m) := by
    simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedSafe,
      Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,NatState.ofWords,
      one,dest,two,t10,t12,inRange]
    have := fit.out; omega
  obtain ⟨fs,u,mu,save,ct,post⟩ := saveHeaderBit.runFixed pub macros t m hsafe
  refine ⟨_,u,mu,read.seq save,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cost ct),?_⟩
  rw [post]
  constructor
  · simpa (config := {decide:=true}) [saveHeaderBit, requireLt, Code.block, Code.fixedEval, Code.evalNat,
      addressOp,NatState.ofWords,BroadcastFrame.Stable,two,t12,inRange] using st
  · constructor
    · simp (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,one]
    · simpa (config := {decide:=true}) [saveHeaderBit,requireLt,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,NatState.ofWords,two,t12,inRange,t10,dest,memEq] using copied_next_C130 f original i

/-- The complete prefix copy has the exact memory image and preserves the
stable control registers at a cost linear in its declared width. -/
theorem copyHeader_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) (stable : f.Stable (readings s)) :
    BoundedRun pub macros copyHeader s m (2+f.header*(copyHeaderBit.slots+1))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  let t := Function.update s 10 (s 0)
  have reset : Runs pub macros (.copy 10 0) s m [tick w] t m := Runs.localStep m rfl rfl
  have start : CopyAt f (readings m) 0 (.ofWords t m) := by
    refine ⟨?_,?_,(copied_zero ..).symm⟩
    · simpa (config := {decide:=true}) [t,NatState.ofWords,readings,BroadcastFrame.Stable,Function.update]
        using stable
    · simpa [t,NatState.ofWords,readings] using stable.1
  obtain ⟨es,u,mu,run,cost,hpost⟩ := run_counted_loop pub macros 10 6 copyHeaderBit
    f.header copyHeaderBit.slots (CopyAt f (readings m))
    (fun _ _ h ↦ ⟨h.2.1,h.1.2.2.2.2.2.2.1⟩)
    (fun i hi s' m' inv ↦ copyHeaderBit_run f pub macros (readings m) bits image fit i hi s' m' inv)
    0 (Nat.zero_le _) t m start
  refine ⟨_,u,mu,reset.seq run,?_,hpost.1,hpost.2.2⟩
  change 1+traceCost es ≤ _
  simp only [Nat.sub_zero] at cost
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAPartnerLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

private theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCompareBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem headerStable_of_low {f : BroadcastFrame} {s t : Bank w}
    (hs : f.Stable (readings s)) (low : ∀ i : Reg, i.val ≤ 9 ∨ i = 14 → t i = s i) :
    f.Stable (readings t) := by
  have h (i : Reg) (hi : i.val ≤ 9 ∨ i = 14) : readings t i = readings s i :=
    congrArg Fin.val (low i hi)
  simp only [BroadcastFrame.Stable, h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 14 (by decide)]
  exact hs

private theorem eq_from_return {x y : Reg} {s m es t mt}
    (r : Runs pub macros (requireEq x y) s m es t mt) : s x = s y := by
  obtain ⟨_,_,h⟩ := r.splitEq
  by_contra hn
  rw [ite_eq_right hn] at h
  cases h with | atom ha _ _ => cases ha

/-- One returning comparison checks the actual physical word against the word at the
copied-header address. Conversely, equal words cause a return within the slot bound. -/
theorem compareHeaderBit_paths {m : Memory w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    {s : Bank w} (stable : f.Stable (readings s)) (partner : (s 11).val < f.teams)
    (other : (s 11).val ≠ f.team) (more : (s 10).val < f.header) :
    ∃ t, f.Stable (readings t) ∧ t 11 = s 11 ∧ (t 10).val = (s 10).val+1 ∧
      ((m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) →
        ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots) ∧
      ∀ {es u mu}, Runs pub macros compareHeaderBit s m es u mu → u = t ∧ mu = m ∧
        m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
  obtain ⟨gs,a,read,cost,low⟩ := readPhysical_run f pub macros s m 11 10 12 (by decide)
    image fit partner other (more.trans_le fit.cap)
  have a12 : a 12 = m (f.addr (s 11).val (s 10).val) := by simpa using low 12 (by decide)
  have keep (i : Reg) (hi : i.val < 30) (hd : i ≠ 12) : a i = s i := by simpa [hd] using low i hi
  let b := Function.update a (13 : Reg) (BinaryOp.add.eval (a 9) (a 10))
  have add : Runs pub macros (.binary .add 13 9 10) a m [tick w] b m := .localStep m rfl rfl
  have dest : (s 9).val = f.dst := stable.2.2.2.2.2.2.2.2.2.1
  have ptr : (b 13).val = f.dst + (s 10).val := by
    simp only [b, Function.update_self, BinaryOp.eval, Fin.val_add, keep 9 (by decide) (by decide),
      keep 10 (by decide) (by decide), dest]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  let c := Function.update b (15 : Reg) (m (b 13).val)
  have load : Runs pub macros (.load 15 13) b m
      [⟨.ordinary (some ((b 13).val, none)),[m (b 13).val],[],.plus⟩] c m :=
    Runs.load pub macros 15 13 b m
  have eqv : c 12 = c 15 ↔ m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val) := by
    rw [show c 12 = a 12 from by simp (config := {decide := true}) [c,b],
      show c 15 = m (b 13).val from Function.update_self .., a12, ptr]
  let t := Function.update c (10 : Reg) (BinaryOp.add.eval (c 10) (c 1))
  have inc : Runs pub macros (.binary .add 10 10 1) c m [tick w] t m := .localStep m rfl rfl
  have lowT (i : Reg) (hi : i.val < 30) (h10 : i ≠ 10) (h12 : i ≠ 12) (h13 : i ≠ 13) (h15 : i ≠ 15) :
      t i = s i := by simp [t,c,b,h10,h13,h15,keep i hi h12]
  have st : f.Stable (readings t) := by
    apply headerStable_of_low stable
    intro i hi
    have bound (x : Reg) (hx : 9 < x.val) (hx' : x ≠ 14) : i ≠ x := by
      rintro rfl
      rcases hi with h | h
      · omega
      · exact hx' h
    have small : i.val < 30 := by rcases hi with h | rfl <;> omega
    exact lowT i small (bound 10 (by decide) (by decide)) (bound 12 (by decide) (by decide))
      (bound 13 (by decide) (by decide)) (bound 15 (by decide) (by decide))
  have one : (s 1).val = 1 := stable.2.1
  have next : (t 10).val = (s 10).val + 1 := by
    simp (config := {decide := true}) only [t,c,b, Function.update_self,
      Function.update_of_ne (by decide : (10:Reg) ≠ 15), Function.update_of_ne (by decide : (10:Reg) ≠ 13),
      Function.update_of_ne (by decide : (1:Reg) ≠ 15), Function.update_of_ne (by decide : (1:Reg) ≠ 13),
      BinaryOp.eval, Fin.val_add, keep 10 (by decide) (by decide), keep 1 (by decide) (by decide), one]
    exact Nat.mod_eq_of_lt (by have := fit.out; omega)
  have forward (ok : m (f.addr (s 11).val (s 10).val) = m (f.dst + (s 10).val)) :
      ∃ es, Runs pub macros compareHeaderBit s m es t m ∧ traceCost es ≤ compareHeaderBit.slots := by
    have nop : Runs pub macros .nop c m [tick w] c m := .localStep m rfl rfl
    have ck : Runs pub macros (requireEq 12 15) c m [tick w,tick w] c m :=
      .ifEq (by simpa only [eqv.mpr ok, ite_true] using nop)
    refine ⟨_,read.seq (add.seq (load.seq (ck.seq inc))),?_⟩
    change traceCost (gs ++ _) ≤ (readPhysical 11 10 12).slots + _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append]
    change traceCost gs + 5 ≤ (readPhysical 11 10 12).slots + 6
    omega
  refine ⟨t,st,lowT 11 (by decide) (by decide) (by decide) (by decide) (by decide),next,forward,?_⟩
  intro es u mu run
  obtain ⟨_,_,_,_,_,r₀,remaining⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := read.unique_of_deterministic (by decide) r₀
  obtain ⟨_,_,_,_,_,r₁,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := add.unique_of_deterministic rfl r₁
  obtain ⟨_,_,_,_,_,r₂,remaining⟩ := Runs.seq_iff.mp remaining
  obtain ⟨_,rfl,rfl⟩ := load.unique_of_deterministic rfl r₂
  obtain ⟨_,_,_,_,_,guard,_⟩ := Runs.seq_iff.mp remaining
  have ok := eqv.mp (eq_from_return guard)
  obtain ⟨_,normal,_⟩ := forward ok
  obtain ⟨_,hu,hm⟩ := run.unique_of_deterministic (by decide) normal
  exact ⟨hu,hm,ok⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallInversion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- For a true guard a returned loop trace splits into one body and its tail. -/
theorem while_next {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : s x < s y) :
    ∃ gs u mu hs, es = tick w :: (gs ++ hs) ∧ Runs pub macros body s m gs u mu ∧
      Runs pub macros (.whileLt x y body) u mu hs t mt := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => contradiction
  | whileStep _ first tail => exact ⟨_,_,_,_,rfl,first,tail⟩

/-- A false guard ends the loop immediately with a single unsigned tick. -/
theorem while_last {x y : Reg} {body : Code} {s m es t mt}
    (run : Runs pub macros (.whileLt x y body) s m es t mt) (guard : ¬ s x < s y) :
    es = [tick w] ∧ t = s ∧ mt = m := by
  cases run with
  | atom ha _ _ => cases ha
  | whileDone => exact ⟨rfl,rfl,rfl⟩
  | whileStep => contradiction

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACheckLoop
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {c a b : Code}
  {s : Bank w} {m : Memory w} {cost ca cb : ℕ} {ok oa ob : Prop} {P Q : NatState → Prop}

/-- A bounded deterministic return can be used as an unconditional stage. -/
theorem BoundedRun.asTest (run : BoundedRun pub macros c s m cost P) (hd : c.deterministic = true) :
    TestRun pub macros c s m cost True P := by
  refine ⟨fun _ => run, ?_⟩
  obtain ⟨gs,u,mu,actual,_,hp⟩ := run
  intro es t mt other
  obtain ⟨_,rfl,rfl⟩ := other.unique_of_deterministic hd actual
  exact ⟨trivial,hp⟩

/-- Join two consecutive tests and add their physical costs. -/
theorem TestRun.seq (first : TestRun pub macros a s m ca oa P)
    (second : ∀ t mt, P (.ofWords t mt) → TestRun pub macros b t mt cb ob Q) :
    TestRun pub macros (.seq a b) s m (ca+cb) (oa ∧ ob) Q := by
  refine ⟨fun ho => (first.complete ho.1).seq (fun t mt h => (second t mt h).complete ho.2),?_⟩
  intro es t mt run
  cases run with
  | atom ha _ _ => cases ha
  | seq r r' =>
    obtain ⟨left,h⟩ := first.sound r
    obtain ⟨right,h'⟩ := (second _ _ h).sound r'
    exact ⟨⟨left,right⟩,h'⟩

/-- Relax the budget, identify the success predicate, and weaken the final state. -/
theorem TestRun.mono {cost' : ℕ} {ok' : Prop} (h : TestRun pub macros c s m cost ok P)
    (fit : cost ≤ cost') (test : ok ↔ ok') (weaken : ∀ z, P z → Q z) :
    TestRun pub macros c s m cost' ok' Q :=
  ⟨fun good => (h.complete (test.mpr good)).mono fit weaken, fun r =>
    ⟨test.mp (h.sound r).1, weaken _ (h.sound r).2⟩⟩

/-- A counted loop with rejecting body tests validates every index in its
half-open interval. Its allowance sums the individual index costs. -/
theorem test_counted_loop (x y : Reg) (body : Code) (N : ℕ) (cost : ℕ → ℕ)
    (good : ℕ → Prop) (I : ℕ → NatState → Prop)
    (regs : ∀ i z, I i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros body t mt (cost i) (good i) (I (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hs : I i (.ofWords s m)) :
    TestRun pub macros (.whileLt x y body) s m ((∑ j ∈ Ico i N, (cost j + 1)) + 1)
      (∀ j, i ≤ j → j < N → good j) (I N) := by
  obtain ⟨hx,hy⟩ := regs _ _ hs
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hs hx ⊢
    have hg : ¬ s x < s y := show ¬ (s x).val < (s y).val by omega
    refine ⟨fun _ => ⟨_,s,m,Runs.whileDone hg,by simp [traceCost,tick,VPVNP.RAMBuckets.cost,
      TeamTranscript.Action.extra],hs⟩,?_⟩
    intro es t mt run
    obtain ⟨_,rfl,rfl⟩ := CellDispatch.while_last run hg
    exact ⟨fun j lo high => (not_lt.mpr lo high).elim,hs⟩
  · have lt : i < N := by omega
    have hg : s x < s y := show (s x).val < (s y).val by omega
    have first := step i lt s m hs
    have next t mt (hn : I (i+1) (.ofWords t mt)) := test_counted_loop x y body N cost good I
      regs step (i+1) lt t mt hn
    constructor
    · intro checks
      obtain ⟨es,t,mt,run,cap,hn⟩ := first.complete (checks i le_rfl lt)
      obtain ⟨fs,z,mz,tail,cap',post⟩ := (next t mt hn).complete (fun j lo hi => checks j (by omega) hi)
      refine ⟨_,z,mz,Runs.whileStep hg run tail,?_,post⟩
      change 1 + traceCost (es ++ fs) ≤ _
      rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,
        Finset.sum_eq_sum_Ico_succ_bot lt]
      omega
    · intro es t mt run
      obtain ⟨gs,z,mz,fs,_,r,r'⟩ := CellDispatch.while_next run hg
      obtain ⟨pass,hn⟩ := first.sound r
      obtain ⟨rest,post⟩ := (next z mz hn).sound r'
      exact ⟨fun j lo hi => (Nat.eq_or_lt_of_le lo).elim (fun he => he ▸ pass) (fun h' => rest j h' hi),post⟩
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastCompare
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}

private theorem mem_eq_of_readings {m' : Memory w} (h : readings m' = readings m) : m' = m :=
  funext fun j => Fin.ext (congrFun h j)

private theorem comparePartner (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (2 + f.header*(compareHeaderBit.slots+1))
      (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) (fun s => f.Stable (readings s))
      (fun i => ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) := by
  suffices all : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w, f.Stable (readings s) →
      (s 11).val = i →
      TestRun pub macros (.seq (.copy 10 0) (.whileLt 10 6 compareHeaderBit)) s m
        (2 + f.header*(compareHeaderBit.slots+1))
        (∀ j < f.header, m (f.addr i j) = m (f.dst+j))
        (fun z => f.Stable z.reg ∧ z.reg 11 = i ∧ z.mem = readings m) by
    constructor
    · intro i hi other s hs pos good
      obtain ⟨es,t,mt,r,c,st,ti,tm⟩ := (all i hi other s hs pos).complete good
      obtain rfl := mem_eq_of_readings tm
      exact ⟨es,t,r,c,st,Fin.ext (ti.trans pos.symm)⟩
    · intro i hi other s hs pos es t mt run
      obtain ⟨good,st,ti,tm⟩ := (all i hi other s hs pos).sound run
      exact ⟨mem_eq_of_readings tm,st,Fin.ext (ti.trans pos.symm),good⟩
  intro i hi other s hs pos
  let ok (j : ℕ) := m (f.addr i j) = m (f.dst+j)
  let Inv (j : ℕ) (z : NatState) := f.Stable z.reg ∧ z.reg 11 = i ∧ z.reg 10 = j ∧ z.mem = readings m
  have step : ∀ j < f.header, ∀ t mt, Inv j (.ofWords t mt) →
      TestRun pub macros compareHeaderBit t mt compareHeaderBit.slots (ok j) (Inv (j+1)) := by
    rintro j hj t mt ⟨st,hp,hj',hm⟩
    have eqm : mt = m := mem_eq_of_readings hm
    subst mt
    change (t 11).val = i at hp
    change (t 10).val = j at hj'
    obtain ⟨u,stable,part,next,forward,sound⟩ := compareHeaderBit_paths (macros := macros)
      f image fit st (hp ▸ hi) (hp ▸ other) (hj' ▸ hj)
    have post : Inv (j+1) (.ofWords u m) :=
      ⟨stable,(congrArg Fin.val part).trans hp,next.trans (congrArg (· + 1) hj'),rfl⟩
    constructor
    · intro check
      obtain ⟨es,r,c⟩ := forward (by simpa only [hp,hj'] using check)
      exact ⟨es,u,m,r,c,post⟩
    · intro es v mv run
      obtain ⟨rfl,rfl,eq⟩ := sound run
      exact ⟨by simpa only [hp,hj'] using eq,post⟩
  let u := Function.update s 10 (s 0)
  have start : Runs pub macros (.copy 10 0) s m [tick w] u m := .localStep m rfl rfl
  have inv : Inv 0 (.ofWords u m) := by
    refine ⟨?_,?_,?_,rfl⟩
    · simpa (config := {decide := true}) [BroadcastFrame.Stable,NatState.ofWords,readings,u] using hs
    · simpa (config := {decide := true}) [NatState.ofWords,readings,u] using pos
    · simpa [NatState.ofWords,readings,u] using hs.1
  have chk := test_counted_loop 10 6 compareHeaderBit f.header (fun _ => compareHeaderBit.slots)
    ok Inv (fun _ _ h => ⟨h.2.2.1,h.1.2.2.2.2.2.2.1⟩) step 0 (Nat.zero_le _) u m inv
  constructor
  · intro good
    obtain ⟨es,t,mt,r,c,st,hp,_,hm⟩ := chk.complete (fun j _ hj => good j hj)
    refine ⟨_,t,mt,start.seq r,?_,st,hp,hm⟩
    change 1 + traceCost es ≤ _
    have bound : traceCost es ≤ f.header*(compareHeaderBit.slots+1)+1 := by
      simpa [Finset.sum_const] using c
    omega
  · intro es t mt run
    obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
    obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl start
    obtain ⟨pass,st,hp,_,hm⟩ := chk.sound loop
    exact ⟨fun j hj => pass j (Nat.zero_le _) hj,st,hp,hm⟩

private theorem stablePartner (f : BroadcastFrame) :
    PartnerRegs f.teams f.team (fun s : Bank w => f.Stable (readings s)) where
  values _ h := ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
  counter s hs v := by
    simpa (config := {decide := true}) [BroadcastFrame.Stable, readings] using hs

private theorem partnerStart {s : Bank w} (f : BroadcastFrame) (hs : f.Stable (readings s)) :
    ∃ u, Runs pub macros (.copy 11 0) s m [tick w] u m ∧ f.Stable (readings u) ∧ (u 11).val = 0 :=
  ⟨_,Runs.localStep m rfl rfl,(stablePartner f).counter s hs _,by rw [Function.update_self]; exact hs.1⟩

/-- Equal incident prefixes give an actual returning scan bounded linearly in the teams and bits. -/
theorem compareHeaders_run {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s))
    (good : ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j)) :
    ∃ es t, Runs pub macros compareHeaders s m es t m ∧
      traceCost es ≤ 2+f.teams*(6+f.header*(compareHeaderBit.slots+1)) ∧
      f.Stable (readings t) ∧ (t 11).val = f.teams := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨es,t,r,c,st,fin⟩ := partnerLoop_complete (stablePartner f) (comparePartner f image fit)
    good u stable' (zero ▸ Nat.zero_le _)
  refine ⟨_,t,init.seq r,?_,st,fin⟩
  change 1 + traceCost es ≤ _
  rw [zero,Nat.sub_zero,show 2+f.header*(compareHeaderBit.slots+1)+4 =
    6+f.header*(compareHeaderBit.slots+1) by omega] at c
  omega

/-- A returning scan validates every word in every incident prefix against the saved copy. -/
theorem compareHeaders_sound {s : Bank w} (f : BroadcastFrame)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (stable : f.Stable (readings s)) {es t mt} (run : Runs pub macros compareHeaders s m es t mt) :
    mt = m ∧ f.Stable (readings t) ∧ (t 11).val = f.teams ∧
      ∀ i < f.teams, i ≠ f.team → ∀ j < f.header, m (f.addr i j) = m (f.dst+j) := by
  obtain ⟨u,init,stable',zero⟩ := partnerStart (pub := pub) (macros := macros) (m := m) f stable
  obtain ⟨u',mu,_,_,_,first,loop⟩ := Runs.seq_iff.mp run
  obtain ⟨_,rfl,rfl⟩ := first.unique_of_deterministic rfl init
  exact partnerLoop_sound (stablePartner f) (comparePartner f image fit) stable' zero loop

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISABroadcastProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem copy_agrees_iff {w : ℕ} (f : BroadcastFrame) {base : ℕ}
    (fit : f.Fits w base) (m : ℕ → ℕ) (mt : Memory w)
    (image : readings mt = f.copied m f.header) :
    (∀ v < f.teams, v ≠ f.team → ∀ j < f.header, mt (f.addr v j) = mt (f.dst+j)) ↔ f.Agrees m := by
  have eq (v : ℕ) (hv : v < f.teams) (hd : v ≠ f.team) (j : ℕ) (hj : j < f.header) :
      mt (f.addr v j) = mt (f.dst+j) ↔ m (f.addr v j) = m (f.addr f.partner j) := by
    have before : f.addr v j < f.dst :=
      (f.addr_lt_input fit hv hd (hj.trans_le fit.cap)).trans_le
        (fit.input.trans (by have := fit.frame; omega))
    rw [←Fin.val_inj]
    change readings mt (f.addr v j) = readings mt (f.dst+j) ↔ _
    rw [image, f.copied_before m f.header _ before, f.copied_at m hj]
  exact ⟨fun h v hv hd j hj ↦ (eq v hv hd j hj).mp (h v hv hd j hj),
    fun h v hv hd j hj ↦ (eq v hv hd j hj).mpr (h v hv hd j hj)⟩

/-- On actual Boolean input words, the native broadcast checker returns exactly
when the physical prefixes agree. Its returned scratch memory contains the
reference prefix and preserves all words outside that interval. -/
theorem readBroadcast_test {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (bits : f.ReferenceBits (readings m)) :
    TestRun pub macros readBroadcast s m f.readTicks (f.Agrees (readings m))
      (fun z ↦ f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header) := by
  obtain ⟨es,t,first,cost,stable⟩ := headerSetup_run f pub macros s m image fit
  have setup : BoundedRun pub macros headerSetup s m headerSetup.slots
      (fun z ↦ f.Stable z.reg ∧ z.mem = readings m) := ⟨es,t,m,first,cost,stable,rfl⟩
  let P (z : NatState) := f.Stable z.reg ∧ z.mem = f.copied (readings m) f.header
  have compare (u : Bank w) (mu : Memory w) (hp : P (.ofWords u mu)) :
      TestRun pub macros compareHeaders u mu (2+f.teams*(6+f.header*(compareHeaderBit.slots+1)))
        (f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    change readings mu = f.copied (readings m) f.header at hm
    have img : f.At (readings pub) (readings mu) := hm ▸ f.copied_image fit image _
    have same := copy_agrees_iff f fit (readings m) mu hm
    constructor
    · intro h
      obtain ⟨fs,z,run,cap,kept,_⟩ := compareHeaders_run f img fit st (same.mpr h) (macros := macros)
      exact ⟨fs,z,mu,run,cap,kept,hm⟩
    · intro fs z mz run
      obtain ⟨rfl,st',_,agree⟩ := compareHeaders_sound f img fit st run
      exact ⟨same.mp agree,st',hm⟩
  have tail (u : Bank w) (mu : Memory w) (hp : f.Stable (readings u) ∧ readings mu = readings m) :
      TestRun pub macros (.seq copyHeader compareHeaders) u mu
        ((2+f.header*(copyHeaderBit.slots+1))+(2+f.teams*(6+f.header*(compareHeaderBit.slots+1))))
        (True ∧ f.Agrees (readings m)) P := by
    obtain ⟨st,hm⟩ := hp
    have same : mu = m := funext fun j ↦ Fin.ext (congrFun hm j)
    subst mu
    exact ((copyHeader_run f pub macros u m image fit bits st).asTest (by decide)).seq compare
  exact ((setup.asTest (by decide)).seq tail).mono le_rfl (by simp) (fun _ h ↦ h)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.RoutingISA.readBroadcast_test := @OAI.Computability.BorderVNP.RoutingISA.readBroadcast_test

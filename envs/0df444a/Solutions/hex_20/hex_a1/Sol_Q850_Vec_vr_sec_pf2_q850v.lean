-- Prove2me | solution 1 for Q850.Vec.vr_sec_pf2_q850v
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T21:38:10.023817+00:00
-- url     : https://prove2.me/submissions/1a9feaff-b796-438a-9e9f-945bb095d94b

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000
import Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
import Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2

section
-- module Solutions.Q850V3.Q810D.Q786.Common
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Mem
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TExec
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

theorem _root_.ChachaPolyCt.DrvTok.TReach.done (hs : ∀ b, St b (S b)) (h : Q S) : TReach k St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), ⟨[], rfl, rfl⟩, h⟩

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

theorem step_running' {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running' hs)) hs (ih h2)

theorem runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) :
    ∃ t a, RunTo prog stop s t a := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | @step s _ _ hp _ ih =>
    by_cases c : stop s
    · exact ⟨_, _, .here c⟩
    obtain ⟨s', hs⟩ := hp
    obtain ⟨t, a, r⟩ := ih s' hs
    exact ⟨t, _, .step c hs r⟩

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A run to `CallStop` that stays nested is a run to `NStop`. -/
theorem nrun_of_staysNested {prog : Program} {t v : State} {tr : List Effect}
    (hn : StaysNested prog t) (h : RunTo prog (CallStop t) t v tr) :
    RunTo prog (NStop t) t v tr := by
  have := hn v tr h
  -- `StaysNested`'s stop is literally `NStop t`
  exact this

/-- An inner call made by both runs at `T` under the contract `hc`, its admissible pair: the
callee runs to its return (or the end of the process) without meeting the outer stop, and the
outer runs continue from there. -/
theorem treach_call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, ImageLoaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, MainStop (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  -- each run exists (the contract's reachability, at the pair `(T b, T b)`)
  have hex : ∀ b, ∃ U tr, RunTo (kernelProgram k) (CallStop (T b)) (T b) U tr := fun b =>
    runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b) (hns b)
      (hpre b) (hpre b) (lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, RunTo (kernelProgram k) (CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  obtain ⟨tr', S', hr', hcl', hq'⟩ := h w U (fun b => runTo_stop (rU b))
    (fun b => by cases b <;> assumption) hlowU (fun b => by cases b <;> assumption)
  refine ⟨fun b => trs b ++ tr' b, S', fun b => ?_, ctTraceEquiv_append heq hcl', hq'⟩
  have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b)
  refine runTo_compose (nrun_of_staysNested hn (rU b)) (fun u hu hr hs => ?_) (hr' b)
  rcases hst b u hs hr with hm | hsp
  · exact hu (Or.inr (Or.inr hm))
  · exact hu (Or.inr (Or.inl hsp))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Dispatch
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hs : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := h
  obtain ⟨sr, sl, sh, sf, sm⟩ := hs
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hl i (fun h => hi (sl i h)),
    fun i hi => hh i (fun h => hi (sh i h)), fun hi => hf (fun h => hi (sf h)), hp, hv,
    fun a ha => hm a (fun h => ha (sm a h)), rest⟩

/-- Registers outside `S`'s secret ones that hold equal values may be made public. -/
theorem lowEq_pubRegs {S : Secrets} {s₁ s₂ : State} (P : BitVec 5 → Prop)
    (hP : ∀ i, P i → s₁.regs.read i = s₂.regs.read i) (h : LowEq S s₁ s₂) :
    LowEq { S with regs := fun i => S.regs i ∧ ¬ P i } s₁ s₂ := by
  obtain ⟨hr, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hp : P i
  · exact hP i hp
  · exact hr i (fun h => hi ⟨h, hp⟩)

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

/-- `EnvOk` survives a call that keeps the environment. -/
theorem envOk_of_kept {s₀ s : State} (h : EnvOk s₀) (hk : EnvKept s₀ s) : EnvOk s :=
  ⟨hk.1.trans h.1, fun a ha =>
    isRw_of_pv (hk.2.1 a (inWritableImage_inImage ha)).1 (hk.2.1 a (inWritableImage_inImage ha)).2
      (h.2.1 a ha),
   fun a ha => (hk.2.2 a (Or.inr (Or.inr (Or.inl ha)))).trans (h.2.2 a ha)⟩

theorem memFrame_trans {A B : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : MemFrame A s₁ s₂)
    (h2 : MemFrame B s₂ s₃) : MemFrame (fun a => A a ∨ B a) s₁ s₃ := by
  intro a ha
  have a1 := h1 a (fun h => ha (Or.inl h))
  have a2 := h2 a (fun h => ha (Or.inr h))
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Frame
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Steps
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Probe
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem mainStop_of_tokLike {St : Bool → State → Prop} (h : TokLike St) (sp : BitVec 64) :
    ∀ b, MainStop (St b) sp := by
  intro b u hs hr
  left
  rcases h b u hs hr with e | e <;> rw [e] <;> unfold InMain <;> decide

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.BlCall
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem bl_step {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (offbl tgt : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = tgt)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : TReach k St (fun b => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt (S b)) Q) :
    TReach k St S Q := by
  refine tstepA _ o _ (fun _ s => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt s)
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl) hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) h
  have e1 : (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4) := by
    rw [hpc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have e2 : (S b).pc + offbl = tgt := by rw [hpc b, hbl]
  rw [exec_bl]
  simp only [e1, e2, blS]

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Entry
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Store
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Tail
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.Kept
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem live_disj {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e f : BitVec 64 × Nat} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  induction L with
  | nil => cases he
  | cons h t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd rfl hne
      · exact hp.1 f hf'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact fun a ha hb => hp.1 e he' a hb ha
      · exact ih hp.2 he' hf'

/-- A live block outside the queue's: its bytes are not the queue's. -/
theorem notInO {p : DrvArgs} (hB : DrvBlocks p)
    (hp : p.L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e : BitVec 64 × Nat} (he : e ∈ p.L) (hno : e ∉ p.O) {a : BitVec 64} (ha : InRange e.1 e.2 a) :
    ¬ InLive p.O a := by
  rintro ⟨f, hf, hfa⟩
  exact live_disj hp he (hB.2.2.1 f hf) (fun h => hno (h ▸ hf)) a ha hfa

/-- Every byte of a kept static range. -/
theorem kept_in (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ a, InRange x n a → KeptImg a := by
  intro a ha
  unfold InRange at ha
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [BitVec.toNat_ofNat]
  omega

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q786.TailExec
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, hm, shift64, cmp64,
    CpuState.setPState]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rfl

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } :=
  rfl

end Q786
end

section
-- module Solutions.Q850V3.Q810D.Q788.Exec
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

theorem exec_cbz64 (s : State) (off : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.cbz .W64 false (.gpr d) off) s
      = { s with pc := if s.regs.read d = 0#64 then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : s.regs.read d = 0#64
  · simp only [if_pos hz]
    rw [if_pos (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl
  · simp only [if_neg hz]
    rw [if_neg (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl

theorem exec_cmpi0 (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) 0#12 false) s
      = { s with pstate := cmp64 (s.regs.read n) 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [addWC_add]

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [awc_sub]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q788.WriteU64
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem spAligned_of {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((x &&& 0b1111#64) == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h


end Q788
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrCall
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

/-- A context object lies in a live block outside the queue's. -/
theorem ctxObj_live {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {x : SlotPub} (hx : x ∈ p.ctxs) {a : BitVec 64} (ha : CtxObj x.q a) :
    InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hlive := hl.2 _ hL
  have hin : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
    obtain ⟨hq, a1, a2⟩ := ha
    have hb := hlive.1
    unfold ctxBlock at hb ⊢
    unfold InRange
    simp only at hb ⊢
    have hq8 : 8 ≤ x.q.toNat := by
      rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
      · exfalso
        rw [BitVec.toNat_sub] at hb
        simp only [BitVec.toNat_ofNat] at hb
        have := x.q.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at hb
        simp only [ctxSize] at hb
        omega
      · exact hge
    have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := x.q.isLt
      omega
    rw [he]
    constructor <;> omega
  exact ⟨⟨_, hL, hin⟩, notInO dB hl.1 hL hnO hin⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.ErrTail
/-!
# q796: the `err` command after `ERR_get_error` (`0x1002618` to the next-token tail)

```
1002618 sub  x24, x29, #8
100261c mov  w25, #4
1002620 stur w0, [x29, #-8]
1002624 cbz  x25, 1002684        ; write_all(sp + 0x98, 4): one write of 4 bytes
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem addWC_sub96 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse0
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem exec_madd' (s : State) (d rn rm ra : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (rn == 31#5) = false) (hm : (rm == 31#5) = false) (ha : (ra == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr rn) (.gpr rm) (.gpr ra)) s
      = { s with regs := s.regs.write d ((s.regs.read ra) + (s.regs.read rn) * (s.regs.read rm)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm, ha]

theorem exec_addlsl' (s : State) (d n m : BitVec 5) (sh : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s
      = { s with regs := s.regs.write d (s.regs.read n + shift64 (s.regs.read m) .LSL sh), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false, evalAddSub,
    shiftVal]
  simp only [addWC_add]
  try rfl

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.Parse1
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem cmp64_c' (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z' (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, addWC_sub96]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_hi' (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c', cmp64_z', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.SfLoop
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagBase
/-!
# q796: the exits a parsing command needs

`epi_goal_R` / `malformed_R`: q786's malformed-token exit for a frame `R` inside `main`'s locals
(the parsers' cursor and outputs), not only the loop index's slot. `tag_fail`: `0x1001bb0` with
`w0 = 0`. `next_tail19`: q786's next-token tail without `x19` (the next token's `DrvAt` does not
constrain it; a command may keep its slot index there).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem locals_frame (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : MainLocals p a) :
    MainFrame p a := by
  unfold MainLocals InRange mainLocalsSize at h; unfold MainFrame InRange mainFrameSize; omega


end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagSpec
/-!
# q796: the specification side of `taglen:`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- After `Pre p n lit` (a literal without `0` of length `n`), the token starts with `lit`. -/
theorem tokStr_pre {p : DrvArgs} {n : Nat} {lit : Bytes} (hl : lit.length = n) (h0 : (0#8 : BitVec 8) ∉ lit)
    (hpre : (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n) : ∃ r, tokStr p = lit ++ r := by
  have en : (lit ++ [0#8]).take n = lit := by rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [en] at hpre
  rcases Nat.lt_or_ge (tokStr p).length n with hlt | hge
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, n - (tokStr p).length = m + 1 := ⟨n - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    apply h0
    rw [← hpre]; simp
  · rw [List.take_append_of_le_length hge] at hpre
    exact ⟨(tokStr p).drop n, by rw [← hpre, List.take_append_drop]⟩

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q796.TagTail
/-!
# q796: `taglen:`'s success path from `0x1002908`

```
1002908 adrp x8, 0x1011000          100291c ldr  x0, [x8, x9]
100290c lsl  x9, x19, #4            1002920 bl   EVP_AEAD_CTX_tag_len
1002910 sub  x1, x29, #0x20         1002924 bl   status
1002914 ldr  x8, [x8, #0x8]         1002928 cbz  w0, 0x100296c
1002918 ldp  x3, x2, [x29, #-0x18]  100292c ldur x0, [x29, #-0x20]
                                    1002930 bl   write_u64
                                    1002934 cbz  w0, 0x100296c
                                    1002938 mov  w0, #0x1
                                    100293c b    0x1001bb0   (cbnz w0 → 0x1001c24)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_lsl4 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 4), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

end Q796
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewX
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem afterClosed_drvSec (p : DrvArgs) : AfterClosed (drvSec p false) :=
  ⟨fun i h => by simp [drvSec]; omega, fun i h => h, fun _ => trivial, trivial⟩

theorem afterClosed_addMem {S : Secrets} (h : AfterClosed S) (M : BitVec 64 → Prop) :
    AfterClosed (addMem S M) := ⟨h.regs, h.vlo, h.vhi, h.flags⟩

theorem xi_mono {S S' : Secrets} {U : Bool → State} (h : XI S U) (hs : S.Sub S') : XI S' U :=
  ⟨h.good, h.il, h.envok, lowEq_mono hs h.low⟩

/-! ## Registers -/

theorem xi_regs {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile)
    (spv pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true) :
    XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, hfl, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- One effect-free instruction under `XI` (registers, stack pointer, `pc`, flags). -/
theorem xstepR {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (spv pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h : XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) hdec rfl
    ho h4 hi hcov hbase hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (xi_regs hX Rf spv pc' ps hpub hfl))

/-- `xstepR` when the instruction keeps `sp` and the flags. -/
theorem xstepR' {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc' })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (h : XI S (fun b => { T b with regs := Rf b, pc := pc' }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc' }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = (T false).sp := fun b => by
    cases b
    · rfl
    · exact hX.low.2.2.2.2.2.2.2.1.symm
  have e : ∀ b, ({ T b with regs := Rf b, pc := pc' } : State) =
      { T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } := fun b => by
    rw [← hsp b]
  refine xstepR htl o i Rf (T false).sp pc' (fun b => (T b).pstate) hdec ho h4 hi hcov hbase hnl hX
    hpc (fun b => by rw [hx b, e b]) hpub (fun hf => hX.low.2.2.2.1 hf) ?_
  intro hX'
  have ee : (fun b => ({ T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } : State))
      = (fun b => ({ T b with regs := Rf b, pc := pc' } : State)) := funext fun b => (e b).symm
  rw [ee] at hX' ⊢
  exact h hX'

/-! ## Memory -/

theorem xi_mem {S : Secrets} {T : Bool → State} (h : XI S T) (m' : Bool → Memory) (pc' : BitVec 64)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hprot : ∀ b x, Prot (T b).mem x → (m' b).read8 x = (T b).mem.read8 x)
    (hlow : ∀ a, ¬ S.mem a → (m' false).read8 a = (m' true).read8 a) :
    XI S (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  have notRw : ∀ b x (pm : Perm), (T b).mem.perm x = some pm → pm ≠ Perm.rw → ¬ IsRw (T b).mem x :=
    fun b x pm hp hne hrw => hne (Option.some.inj (hp.symm.trans hrw.1))
  refine ⟨fun b => ⟨fun i hi => ?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, fun b => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := (g b).1 i hi
    refine ⟨(hpv b _).1.trans c1, ?_⟩
    rw [hprot b _ (Or.inl (notRw b _ _ c1 (by decide)))]
    exact c2
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.perm ≠ Perm.rw := fun e => by rw [e] at hf; revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inl (notRw b _ _ a1 hne))]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InGot (gotAddr + BitVec.ofNat 64 i) := by
        unfold InGot gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi ⊢
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inr (Or.inl hin))]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    exact ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha),
      fun a ha => (hprot b a (Or.inr (Or.inr ha))).trans (e3 a ha)⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a, hlow, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩

theorem storeOk_of_off {m : Memory} {ea : BitVec 64} {n : Nat} (hw : RwN m ea n)
    (hni : ∀ i, i < n → ¬ InImage (ea + BitVec.ofNat 64 i)) : StoreOk m ea n := by
  refine ⟨hw, fun i hi => ⟨fun h => hni i hi ?_, fun h => hni i hi ?_⟩⟩
  · unfold InGot gotAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat, gotLen] at h ⊢; omega
  · unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat] at h ⊢; omega

/-- A protected byte is not one of the stored bytes. -/
theorem prot_ne {m : Memory} {ea : BitVec 64} {n : Nat} (h : StoreOk m ea n) {x : BitVec 64}
    (hx : Prot m x) : ∀ i, i < n → x ≠ ea + BitVec.ofNat 64 i := by
  intro i hi e
  subst e
  rcases hx with h1 | h1 | h1
  · exact h1 (h.1 i hi)
  · exact (h.2 i hi).1 h1
  · exact (h.2 i hi).2 h1

theorem xi_store64 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 64)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 8)
    (hv : v false = v true ∨ ∀ i, i < 8 → S.mem (ea + BitVec.ofNat 64 i)) :
    XI S (fun b => { T b with mem := (T b).mem.write64 ea (v b), pc := pc' }) := by
  refine xi_mem h _ pc' (fun b x => write64_pv (v b) (hw b).1 x) (fun b x hx => ?_) (fun a ha => ?_)
  · exact read8_write64_off _ _ _ _ (off_of_ne (prot_ne (hw b) hx))
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write64_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hoff : Off a ea 8 := off_of_ne fun i hi e => ha (e ▸ hs i hi)
      rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
      exact h.low.2.2.2.2.2.2.1 a ha

end Q804.New

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A doubleword store under `XI`. -/
theorem xstepStr {S : Secrets} {T : Bool → State} (htl : TokLike St) (o : Nat) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, RwN (T b).mem ea sz.bytes)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz ea (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q :=
  tstepStr _ o sz rt addr ea v hdec rfl ho h4 hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hw hv h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewExec
/-!
# q804 `new:`: instruction lemmas (`stp`/`ldp` with write-back, `csel`, `csinc`, `cmp` immediate)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

/-- `csinc xd, xn, xzr, c`. -/
theorem exec_csincz (s : State) (d n : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) .xzr c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else 1#64),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hc]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := cmp64 (s.regs.read n) (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

/-- `GT` after `cmp x, #0` for `x < 2^63`: `x > 0`. -/
theorem cond_gt0 (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    ConditionHolds .GT (cmp64 x 0#64) = decide (0 < x.toNat) := by
  have hz : (cmp64 x 0#64).z = decide (x = 0#64) := cmp64_z x 0#64
  have hn : (cmp64 x 0#64).n = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : (cmp64 x 0#64).v = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true, BitVec.toNat_signExtend]
    have h1 : (~~~0#64 : BitVec 64).msb = true := by decide
    have h2 : x.msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
    rw [h1, h2]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [bne_eq_false_iff_eq]
    congr 1
    simp only [eq_iff_iff]
    omega
  show (!(cmp64 x 0#64).z && ((cmp64 x 0#64).n == (cmp64 x 0#64).v)) = _
  rw [hz, hn, hv]
  by_cases h : x = 0#64
  · subst h; decide
  · have : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) h
      · exact h0
    simp [h, this]

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewCall
/-!
# q804 `new:`: crossing a `CtCall` contract under `XI`, and `OPENSSL_malloc`

`xcall` crosses any callee contract from a pair under `XI S` (the caller's secrets `S`), giving
the callee's postcondition and the low-equivalence for its output secrets. `xi_after` rebuilds
`XI` after the call. `xcall_malloc` is `OPENSSL_malloc` (`OsslOk.malloc`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call under `XI` (any `CtCall` contract). -/
theorem xcall {entry : BitVec 64} {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (hc : CtCall (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ U : Bool → State, (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) (fun _ U h1 h2 h3 h4 => h U h1 h2 h3 h4)
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- `XI` after a call that returned (`AbiReturn`), for output secrets inside `S`. -/
theorem xi_after {S S' : Secrets} {T U : Bool → State} (hX : XI S T)
    (hil : ∀ b, ImageLoaded (U b)) (hlow : LowEq S' (U false) (U true)) (hs : S'.Sub S)
    (hk : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) (hrun : ∀ b, (U b).status = .Running) :
    XI S U :=
  ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hk b).2]; exact (hX.good b).2.2⟩, hil,
    fun b => envOk_of_kept (hX.envok b) (hk b).1, lowEq_mono hs hlow⟩

theorem lowEq_pub030 {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (pub030 S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl <;> assumption) h

/-- The allocator's output secrets lie in `S` when `S` is `AfterClosed` and holds the stack. -/
theorem heapSecOut_sub {S : Secrets} (hcl : AfterClosed S) (p : HeapArgs) (s₀ : State)
    (hp : p.sec = pub030 S) (hstk : ∀ a, stackBelow p.stackLo s₀.sp a → S.mem a) :
    (heapSecOut p s₀).Sub S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
  · rcases hi with h | ⟨h, -⟩
    · rw [hp] at h; exact h.1
    · exact hcl.regs i h
  · rcases hi with h | h
    · rw [hp] at h; exact h
    · exact hcl.vlo i h
  · rcases ha with h | h
    · rw [hp] at h; exact h
    · exact hstk a h

/-- `OPENSSL_malloc(req)` under `XI`. -/
theorem xcall_malloc {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslMallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslMallocAddr)
    (hne : r ≠ osslMallocAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0 - 8#64) (req + 8) ∧
        readLe (U b).mem ((U b).regs.read 0 - 8#64) 8 = req ∧
        HInv env (L ++ [((U b).regs.read 0 - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
          (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := mArgs S L R bb nn tt req lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.malloc env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, hhs, hstk b⟩, h0 b, hreq⟩
    obtain ⟨s1, s2, s3⟩ := hstk b
    exact ⟨by simp only [pp, mArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecret
/-!
# q804: `secret(n, room)` (`0x100382c`), its prologue

```
100382c stp  x29, x30, [sp, #-48]!     1003844 mov  x29, sp
1003830 cmp  x0, x1                    1003848 cmp  x8, #1
1003834 stp  x20, x19, [sp, #32]       100384c csinc x0, x8, xzr, hi
1003838 mov  x19, x0                   1003850 bl   OPENSSL_malloc
100383c csel x8, x0, x1, hi
1003840 str  x21, [sp, #16]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}


/-! ## Small helpers -/

/-- Writing a register keeps the public registers equal when the value is public or the register
secret. -/
theorem pubw {S : Secrets} {R : Bool → RegFile}
    (hR : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5)
    (v : Bool → BitVec 64) (hv : ¬ S.regs d → v false = v true) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d (v false)).read i = ((R true).write d (v true)).read i := by
  intro i hi
  rw [rd_write, rd_write]
  by_cases e : i = d
  · subst e; simp only [if_true]; exact hv hi
  · simp only [e, if_false]; exact hR i hi

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecLoop
/-!
# q804: `secret(n, room)`'s read loop: the invariant `SecL` at `0x1003860`

`SecL … T0 u m n off d W`: run state `W` at the loop head of the `secret` call entered at `T0`,
having read `d` of `n` bytes into the `OPENSSL_malloc` block `u` of `m` bytes.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, InThreadDesc, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, BitVec.toNat_ofNat] at *; omega

theorem envKept_trans {s₁ s₂ s₃ : State} (h1 : EnvKept s₁ s₂) (h2 : EnvKept s₂ s₃) : EnvKept s₁ s₃ :=
  ⟨h2.1.trans h1.1, fun a ha => ⟨(h2.2.1 a ha).1.trans (h1.2.1 a ha).1,
    (h2.2.1 a ha).2.trans (h1.2.1 a ha).2⟩, fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

/-! ## `secret`'s request -/

/-! ## The prologue's memory -/

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewExitV
/-!
# q804: the exit path's view (`ExitView`) survives a memory frame that misses its bytes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

theorem exitBytes_facts {a : BitVec 64} (h : ExitBytes a) :
    InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, HeapStatic, InErrno, finiBoundsAddr,
    oflHeadAddr, oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    libcAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr, BitVec.toNat_ofNat,
    BitVec.toNat_add] at *
  omega

theorem readLe_keep {fp : BitVec 64 → Prop} {s s' : State} (hf : MemFrame fp s s')
    (hfp : ∀ a, ExitBytes a → ¬ fp a) (A : BitVec 64) (l : Nat)
    (hsub : ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 j)) :
    readLe s'.mem A l = readLe s.mem A l :=
  readLe_congr fun j hj => (hf _ (hfp _ (hsub j hj))).2.2

theorem exitView_frame {fp : BitVec 64 → Prop} {s s' : State} (hv : ExitView s) (hk : EnvKept s s')
    (hf : MemFrame fp s s') (hfp : ∀ a, ExitBytes a → ¬ fp a) : ExitView s' := by
  have hpv : ∀ a, ExitBytes a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a :=
    fun a ha => hk.2.1 a (exitBytes_facts ha).1
  have rng : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro A l off len h1 h2 h3 j hj
    apply h3
    unfold InRange
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : off < 2 ^ 64 := by omega
    have : j < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have e0 : ∀ A : BitVec 64, A = A + BitVec.ofNat 64 0 := fun A => by simp
  have keep : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      readLe s'.mem (A + BitVec.ofNat 64 off) l = readLe s.mem (A + BitVec.ofNat 64 off) l :=
    fun A l off len h1 h2 h3 => readLe_keep hf hfp _ l (rng A l off len h1 h2 h3)
  have fb : ∀ a, InRange finiBoundsAddr 16 a → ExitBytes a := fun a h => Or.inl (Or.inl h)
  have oh : ∀ a, InRange oflHeadAddr 8 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inl h))
  have ol : ∀ a, InRange oflLockAddr 4 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inr (Or.inl h)))
  have su : ∀ a, InRange stdinUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have so : ∀ a, InRange stdoutUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have se : ∀ a, InRange stderrUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have sf : ∀ a, InRange stderrFileAddr 0xe8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := hv
  refine ⟨fun a ha => isReadable_of_pv (hpv a ha).1 (hpv a ha).2 (v1 a ha),
    fun a ha => isRw_of_pv (hpv a (ol a ha)).1 (hpv a (ol a ha)).2 (v2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have a1 := keep finiBoundsAddr 8 0 16 (by decide) (by decide) fb
    have a2 := keep finiBoundsAddr 8 8 16 (by decide) (by decide) fb
    rw [← e0] at a1
    rw [a1, show finiBoundsAddr + 8#64 = finiBoundsAddr + BitVec.ofNat 64 8 from rfl, a2]; exact v3
  · have a1 := keep oflHeadAddr 8 0 8 (by decide) (by decide) oh
    rw [← e0] at a1; rw [a1]; exact v4
  · have a1 := keep oflLockAddr 4 0 4 (by decide) (by decide) ol
    rw [← e0] at a1; rw [a1]; exact v5
  · have hb : ExitBytes (libcAddr + 3#64) := Or.inr (by
      unfold InRange libcAddr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [(hf _ (hfp _ hb)).2.2]; exact v6
  · have a1 := keep stdinUsedAddr 8 0 8 (by decide) (by decide) su
    rw [← e0] at a1; rw [a1]; exact v7
  · have a1 := keep stdoutUsedAddr 8 0 8 (by decide) (by decide) so
    rw [← e0] at a1; rw [a1]; exact v8
  · have a1 := keep stderrUsedAddr 8 0 8 (by decide) (by decide) se
    rw [← e0] at a1; rw [a1]; exact v9
  · have a1 := keep stderrFileAddr 4 0x8c 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8c#64 = stderrFileAddr + BitVec.ofNat 64 0x8c from rfl, a1]; exact v10
  · have a1 := keep stderrFileAddr 8 8 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x10 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8#64 = stderrFileAddr + BitVec.ofNat 64 8 from rfl,
      show stderrFileAddr + 0x10#64 = stderrFileAddr + BitVec.ofNat 64 0x10 from rfl, a1, a2]; exact v11
  · have a1 := keep stderrFileAddr 8 0x28 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x38 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x28#64 = stderrFileAddr + BitVec.ofNat 64 0x28 from rfl,
      show stderrFileAddr + 0x38#64 = stderrFileAddr + BitVec.ofNat 64 0x38 from rfl, a1, a2]; exact v12

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecRead
/-!
# q804: one `read` of `secret`'s loop (`0x1003860`–`0x1003870`, then `read(0, u + d, n - d)`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem u_ge8 {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64) (hu : (u - 8#64).toNat + (m + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat := by
  rcases Nat.lt_or_ge u.toNat 8 with h | h
  · exfalso
    rw [BitVec.toNat_sub] at hu; simp only [BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
  · exact h

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecStep
/-!
# q804: the rest of an iteration of `secret`'s loop (`0x1003874`–`0x1003880`), or `exit(2)`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem readBytes_split (m : Memory) (a : BitVec 64) (d r : Nat) :
    readBytes m a (d + r) = readBytes m a d ++ readBytes m (a + BitVec.ofNat 64 d) r := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem take_drop_split (l : List (BitVec 8)) (off d r : Nat) :
    (l.drop off).take (d + r) = (l.drop off).take d ++ (l.drop (off + d)).take r := by
  rw [List.take_add, List.drop_drop]

theorem ofNat_sub_ofNat (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := a - b) (by omega)]
  omega

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewSecEnd
/-!
# q804: `secret(n, room)` as a call lemma (`treach_secret`)

The loop (`sec_loop`, by induction on the bytes left), the epilogue (`sec_epi`) and the whole call.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem xi_regs' {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i) :
    XI S (fun b => { T b with regs := Rf b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q804.New
end

section
-- module Solutions.Q850V3.SealEpi
/-!
# q850 `do_seal_open`'s epilogue (`0x10029bc`-`0x10029d8`) and its failure exit

```
10029b8 mov  w0, wzr                 ; failure (from the parse)
10029bc ldp  x20, x19, [sp, #0x90]
10029c0 ldp  x22, x21, [sp, #0x80]
10029c4 ldp  x24, x23, [sp, #0x70]
10029c8 ldp  x26, x25, [sp, #0x60]
10029cc ldp  x28, x27, [sp, #0x50]
10029d0 ldp  x29, x30, [sp, #0x40]
10029d4 add  sp, sp, #0xa0
10029d8 ret                          ; to 0x1001bb0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop} {p : DrvArgs}

theorem nl_29 (o : Nat) (h1 : 0x1950 ≤ o) (h2 : o < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue := by
  constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
    simp [loopHead, mainEpilogue] at this <;> omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealRdCall
/-!
# q850: a generic `read(0, buf, len)` call under `XI` (`rd_call`)

From any pair at `read`'s entry (`x0 = 0`, `x1 = buf`, `x2 = len`, return address `ra`, the same
`sp0` in both runs) to its return: the count `r = readCount`, the effect `RdEff` per run, and `XI`
with the bytes read secret. No frame of the caller is assumed: the stack below `sp0` and the buffer
are the call's only footprint. Reused by every inlined `secret` loop (`rd_loop`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem rd_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len off : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites readAddr) (hne : ra ≠ readAddr)
    (hpc : ∀ b, (X b).pc = readAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 0#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hin : ∀ b, StdinAt (X b) off)
    (h : ∀ (r : Nat) (U : Bool → State), r = readCount (X false).os.fs.stdin off len → r ≤ len →
      XI (addMem S (InRange buf r)) U → (∀ b, RdEff lo sp0 buf off r (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := off } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  refine xcall hio.read pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [readShape]; omega)⟩, by simp [readShape],
      by simp [readShape], by simp [readShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx => by simp [readShape] at hx, fun x hx a ha => ?_, fun x hx a ha hs => ?_,
      fun x hx a ha hf => ?_, ⟨?_, ?_, fun a ha => ?_⟩⟩, hin b, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [readShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [readShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [readShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [readShape, pp] at hx; subst hx; exact (hbuf b a ha).1
    · simp [readShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2.2 hs
    · simp [readShape, pp] at hx; subst hx
      exact (hbuf b a ha).2.1 (frozen_image hf)
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  let r := readCount (X false).os.fs.stdin off len
  have hlen : (X false).os.fs.stdin.length = (X true).os.fs.stdin.length :=
    hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb : ∀ b, readCount (X b).os.fs.stdin off len = r := fun b => by
    cases b; rfl; simp only [r, readCount, hlen]
  have hr : r ≤ len := by simp only [r, readCount]; omega
  have hP : ∀ b, SysPost lo (InBuf (buf, readCount (X b).os.fs.stdin off len)) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (readCount (X b).os.fs.stdin off len) ∧
      readBytes (U b).mem buf (readCount (X b).os.fs.stdin off len) =
        ((X b).os.fs.stdin.drop off).take (readCount (X b).os.fs.stdin off len) ∧
      ∃ e, (X b).os.fs.fds 0#64 = some e ∧ (U b).os = { (X b).os with fs := (X b).os.fs.setFd 0#64 (some { e with offset := off + readCount (X b).os.fs.stdin off len }) } :=
    fun b => (hpost b).2.2
  simp only [hrb] at hP
  have hsp' : ∀ b, SysPost lo (InBuf (buf, r)) (X b) (U b) := fun b => (hP b).1
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (fun a => InBuf (pp.arg.buf, readCount (X false).os.fs.stdin pp.arg.off pp.arg.n) a ∨
        stackBelow pp.stackLo (X false).sp a)).Sub (addMem S (InRange buf r)) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h | h
      · exact Or.inl h
      · right; exact h
      · left; apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI (addMem S (InRange buf r)) U :=
    xi_after (xi_mono hX ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => Or.inl ha⟩) hil hlowU hsub
      (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hsp' b).1.1)
  refine h r U rfl hr hXU (fun b => ⟨?_, fun i h1 h2 => ?_, fun i h1 h2 => (hsp' b).1.2.2.2.2 i h1 h2,
    (hP b).2.1, ?_, fun a _ => (hsp' b).2.2.1 a trivial, ⟨(hsp' b).2.2.2.1,
      fun a _ => (hsp' b).2.2.1 a trivial, fun a ha => ?_⟩, (hsp' b).2.2.2.2.1, (hP b).2.2.1,
      (hP b).2.2.2⟩) (fun b => ?_)
  · rw [(hsp' b).1.2.2.1]; exact hsp b
  · exact (hsp' b).1.2.2.2.1 i h1 h2
  · have := (hsp' b).2.1
    refine memFrame_mono this fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · right; rw [hsp b] at ha; exact ha
  · have hni : InImage a := frozen_image ha
    refine ((hsp' b).2.1 a ?_).2.2
    rintro (h' | h')
    · exact (hbuf b a (by unfold InBuf InRange at h'; unfold InRange; simp only at h'; omega)).2.1 hni
    · rw [hsp b] at h'; exact (hstk b a h').2 hni
  · rw [(hsp' b).1.2.1]; exact hx30 b

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealRdLoop
/-!
# q850: a generic inlined `read_all` loop (`rd_loop`), with explicit pc and registers

The loop `script.c`'s `secret` compiles to when inlined (`do_seal_open`, `do_scatter`,
`do_gather`, `do_vec`), at offset `o` (address `0x1001000 + o`), cursor `rC`, bytes left `rR`:

```
o+0x00 cbz  xR, o+0x28            ; all read
o+0x04 mov  w0, wzr
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   read
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
o+0x24 b    E                     ; short input: exit(2)
```

The caller's state is an abstract invariant `J d b w` (`d` bytes read), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `read`'s effect `RdEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pcA (o j : Nat) : BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (0x1001000 + (o + j)) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_back (o : Nat) (h : o < 2 ^ 40) :
    BitVec.ofNat 64 (0x1001000 + (o + 0x20)) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (0x1001000 + o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem nlA {o j : Nat} (h1 : 0x1950 ≤ o) (h2 : o + j < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ mainEpilogue :=
  nl_29 (o + j) (by omega) h2

theorem addMem_merge {S : Secrets} {u : BitVec 64} {d r n : Nat} (hun : u.toNat + n ≤ 2 ^ 48)
    (hdr : d + r ≤ n) :
    (addMem (addMem S (InRange u d)) (InRange (u + BitVec.ofNat 64 d) r)).Sub
      (addMem S (InRange u (d + r))) := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩
  rcases ha with (h | h) | h
  · exact Or.inl h
  · right; unfold InRange at h ⊢; omega
  · right; unfold InRange at h ⊢
    rw [Q786.toNat_add_ofNat _ _ (by omega)] at h; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBMal
/-!
# q850: a GENERIC inlined `secret` block: `OPENSSL_malloc` then the read loop (`mrd`)

Every inlined `secret(n, room)` of `script.c` (`do_seal_open`, `main`'s `scatter:`/`gather:`,
`do_vec`) compiles to: the request computed into `x0`, `bl OPENSSL_malloc` (offset `obl`), a few
caller-specific instructions (`cbz x0` to `exit(3)`, moves of the pointer into the loop's cursor
register and of `n` into its remaining register, maybe a store of the pointer), then the read loop
`rd_loop` (`RLCode o rC rR …`).

`mal_call`: the call `bl OPENSSL_malloc` at offset `obl` under `XI`, to its return with `MalPost`.
`mrd`: `mal_call`, then the caller's glue `hglue` (from the return to the loop head with the
caller's loop invariant `J u` at `d = 0`), then `rd_loop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- GENERIC: `bl OPENSSL_malloc` at offset `obl` with `x0 = req`, under `XI S`. -/
theorem mal_call {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {obl : Nat} {offm : BitVec 64} (hm : MalCode obl offm)
    {env : HeapEnv} {L : Live} {R bb nn tt req : Nat} {lo sp0 : BitVec 64}
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + obl))
    (hsp : ∀ b, (T b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + osslStackNeed ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ (u : BitVec 64) (U : Bool → State), XI S U → u ≠ 0#64 →
      (∀ b, MalPost HInv env L R bb nn tt lo req obl (T b) u (U b)) → TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, h4⟩ := hm
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = BitVec.ofNat 64 (0x1001000 + (obl + 4)) := by simp only [r, Nat.add_assoc]
  refine bl_step htl obl offm osslMallocAddr hdec (by omega) h4 (nl_29 obl hlo1 (by omega)) htgt
    hX.good hpc ?_
  have hX' : XI S (fun b => blS r osslMallocAddr (T b)) :=
    xi_regs' hX (fun b => (T b).regs.write 30#5 r) osslMallocAddr (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hX.low.1 i hi)
  have hrne : r ≠ osslMallocAddr := by
    rw [er]; intro e
    have := congrArg BitVec.toNat e
    simp only [osslMallocAddr, BitVec.toNat_ofNat] at this
    omega
  refine xcall_malloc hO htl env L R bb nn tt req lo hX' hcl (fun _ => rfl)
    (fun b => by show (T b).sp.toNat % 16 = 0; rw [hsp b]; exact hal) r
    (fun b => by show ((T b).regs.write 30#5 r).read 30#5 = r; rw [rws]) (by rw [er]; exact hra) hrne
    (fun b => by show ((T b).regs.write 30#5 r).read 0#5 = _; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => hH.frame env _ _ _ _ _ (T b) _ (hinv b)
      ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
    hsecL
    (fun b => ⟨by show _ ≤ (T b).sp.toNat; rw [hsp b]; exact hlo,
      by show (T b).sp.toNat ≤ _; rw [hsp b]; exact h48,
      fun a ha => by
        have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
        exact ⟨(hstk b a ha').1, (hstk b a ha').2.1⟩⟩)
    (fun b a ha => by
      have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
      exact (hstk b a ha').2.2)
    (fun a ha => hstkS a (by rw [← hsp false]; exact ha)) (fun b => hhooks b) hhs hreq ?_
  intro U hXU hpost hek hx0
  let u := (U false).regs.read 0#5
  have hu : ∀ b, (U b).regs.read 0#5 = u := fun b => by cases b; rfl; exact hx0.symm
  have hfr : ∀ b, FreshBlock env.others L (U b).mem (u - 8#64) (req + 8) := fun b => by
    have := (hpost b).2.1; rw [show (U b).regs.read 0 = u from hu b] at this; exact this
  have hu0 : u ≠ 0#64 := by
    intro e
    have := (hfr false).2.2.2.1
    rw [e, show ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 by decide] at this
    omega
  refine h u U hXU hu0 fun b => ?_
  obtain ⟨⟨⟨_, hpcU, hspU, hkeep, hvk⟩, hmf, hpk, hbs, hfs, htr, hsa, hsas, hsm, hsg⟩, -, hpre, hinvU⟩ :=
    hpost b
  rw [show (U b).regs.read 0 = u from hu b] at hpre hinvU
  refine ⟨?_, hspU, hu b, fun i h1 h2 => ?_, hvk, hinvU, hfr b, hpre, hmf, fun a ha => ?_, (hek b).1,
    (hek b).2, ⟨hbs, hfs, htr, hsa, hsas, hsm, hsg⟩⟩
  · rw [hpcU]; show ((T b).regs.write 30#5 r).read 30#5 = _; rw [rws, er]
  · rw [hkeep i h1 h2]
    show ((T b).regs.write 30#5 r).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h2)]
  · rcases ha with ha | ha
    · exact hpk a (Or.inl ha)
    · exact hpk a (Or.inr ⟨ha, id⟩)

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBA1
/-!
# q850 `seal:`/`open:`: facts at any body state (`BR`)

`sq_facts` (the slot's context), `bfp_not` (what `BFp` leaves alone), `bfr` (the frame since the
token's entry), `b_scr` (the scratch stack), `b_glob` (the driver's globals), `b_ent` (the slot's
table entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- What `BFp` does not hold. -/
theorem bfp_not {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p w)
    {q : BitVec 64} (hq : ∀ a, CtxObj q a → InLive p.L a ∧ ¬ InLive p.O a) :
    (∀ x, env.others x → ¬ DrvScratch p x → ¬ BFp env p q x) ∧
    (∀ x, KeptImg x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ InLive p.O x → ¬ CtxObj q x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x) := by
  have hScr : ∀ x, DrvScratch p x → env.others x := fun x hx =>
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t w dH
  have hLo : ∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨((hl.2 e he).2 x hx).2.1, ((hl.2 e he).2 x hx).2.2⟩
  have hOL : ∀ x, InLive p.O x → InLive p.L x := fun x ⟨e, he, hx⟩ => ⟨e, dB.2.2.1 e he, hx⟩
  refine ⟨fun x ho hs h => ?_, fun x hk h => ?_, fun x hL hO hE h => ?_, hLo⟩
  · have hi := env.others_offImage x ho
    rcases h with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · exact hs h
    · exact hi (errno_image h)
    · exact hi (errStatic_image h)
    · exact (hLo x (hOL x h)).1 ho
    · exact (hLo x (hq x h).1).1 ho
  · obtain ⟨hi, h1, h2, h3⟩ := hk
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2 hi
    · exact h1 h
    · exact env.others_offImage x (hScr x h) hi
    · exact h3 h
    · exact h2 h
    · exact (hLo x (hOL x h)).2 hi
    · exact (hLo x (hq x h).1).2 hi
  · have hlo := hLo x hL
    rcases h with h | h | h | h | h | h | h
    · exact h.1 hL
    · exact hlo.2 (heapStatic_image h)
    · exact hlo.1 (hScr x h)
    · exact hlo.2 (errno_image h)
    · exact hlo.2 (errStatic_image h)
    · exact hO h
    · exact hE h

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP1
/-!
# q850 `seal:`/`open:` (prover F): the body's state `BR` at `PAt` and under steps

`lf` (facts of the token's entry), `xi_Y` (`XI` at `PAt`), `br0` (`BR` at `PAt`: no blocks, no
input read), `br_step` (GENERIC: a step changing memory only in the scratch stack outside the
frame's cells other than `[fq+0x20, fq+0x28)`, or in the body's blocks off the queue's, keeping
permissions and the OS state except standard input's offset), `br_regs` (registers, `pc`, flags).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem inLive_r {L Lx : Live} {a : BitVec 64} (h : InLive Lx a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_right _ he, ha⟩

theorem inLive_l {L Lx : Live} {a : BitVec 64} (h : InLive L a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_left _ he, ha⟩

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP2
/-!
# q850 `seal:`/`open:` (prover F): `b_exit2_pf`, `exit(2)` from `0x1002dec`

```
1dec mov w0, #2
1df0 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem exit_errS {a : BitVec 64} (h : ExitBytes a) : ¬ ErrStatic a := by
  simp only [ExitBytes, ExitStatics, ErrStatic, InRange, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, bsslThreadLocalAddr,
    muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat, BitVec.toNat_add] at *
  omega


end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP3
/-!
# q850 `seal:`/`open:` (prover F): `BR` across `OPENSSL_malloc` (`br_mal`) and standard input

`br_mal` (GENERIC): `BR` at the `bl OPENSSL_malloc` and `MalPost` give `BR` at the return with the
block `blk u m` appended to `Lx` and its credits spent. `br_stdin`: standard input at `p.pos + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem errS_facts {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ErrStatic, HeapStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr,
    BitVec.toNat_ofNat] at *
  omega

theorem readBytes_len (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP4
/-!
# q850 `seal:`/`open:` (prover F): GENERIC inlined `secret` block on `BAt` (`bsec`)

`bsec`: from `BAt` at `bl OPENSSL_malloc` (offset `obl`, `x0 = max m 1`) to the read loop's exit
`o + 0x28` with `n ≤ m` bytes of standard input read into the new block `blk u m`:
`mal_call`, `br_mal`, the caller's glue `hglue` (from the call's return `U` to the loop head `U'`,
keeping `BR`), then `rd_loop` with the invariant `BR` (input `c + d`), the bytes read, the
registers and memory of `U'` outside the buffer and the scratch stack. A short read goes to
`b_exit2_pf`. The caller's continuation (given inside `hglue`, so it may mention `U'`) gets
`BAt` at `o + 0x28` with the bytes secret and `RdDone` (registers, cursor, memory, bytes).
REUSABLE by any inlined `secret` of `do_seal_open` (nonce, ad, in).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem u_bnd {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64)
    (hu : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) : 8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧
      (u - 8#64).toNat = u.toNat - 8 := by
  have h8 := u_ge8 hne hu
  have e : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h8, ?_, e⟩
  rw [e] at hu; omega

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP5
/-!
# q850 `seal:`/`open:` (prover F): helpers for the three `secret` blocks and the out block

`br_eq` (`BR` of a state with the same memory, OS, `tpidr`, `sp`), `br_st64` (a store into the
frame's cell `[fq + 0x20, fq + 0x28)`), `xLp` (a load of a value known in both runs into any
register), the credits (`costP_snoc`, `cred_k`), `blk_nf` (the body's blocks are off `others`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

variable {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Credits -/

theorem costP_snoc (L : Live) (e : BitVec 64 × Nat) : costP (L ++ [e]) = costP L + mallocPhysCost e.2 := by
  simp [costP]
theorem costC_snoc (L : Live) (e : BitVec 64 × Nat) : costC (L ++ [e]) = costC L + mapCountCost e.2 := by
  simp [costC]
theorem costB_snoc (L : Live) (e : BitVec 64 × Nat) : costB (L ++ [e]) = costB L + mapByteCost e.2 := by
  simp [costB]

end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP6
/-!
# q850 `seal:`/`open:` (prover F): `b_nonce_pf`, the nonce block `0x1002c0c` to `0x1002c50`

```
1c0c cmp   x20, #1
1c10 csinc x0, x20, xzr, hi        ; max(nl, 1)
1c14 bl    OPENSSL_malloc
1c18 str   x0, [sp, #32]
1c1c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c20 ldr   x22, [sp, #32]
1c24 mov   x24, x20
1c28 … read loop (x22 cursor, x24 left), short read -> b 1dec
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `max n 1` by `cmp xn, #1; csinc x0, xn, xzr, hi`. -/
theorem csinc_max (n : Nat) (hn : n < 2 ^ 64) :
    (if ConditionHolds .HI (cmp64 (BitVec.ofNat 64 n) ((1#12 : BitVec 12).zeroExtend 64)) = true then
      BitVec.ofNat 64 n else 1#64) = BitVec.ofNat 64 (max n 1) := by
  rw [cond_hi']
  have e1 : ((1#12 : BitVec 12).zeroExtend 64).toNat = 1 := by decide
  have e2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [e1, e2]
  by_cases h : 1 < n
  · simp only [h, decide_true, if_true]; rw [show max n 1 = n by omega]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rw [show max n 1 = 1 by omega]


end Q850.Seal
end

section
-- module Solutions.Q850V3.SealBP7
/-!
# q850 `seal:`/`open:` (prover F): `b_ad_pf`, the additional data's block `0x1002c50` to `0x1002c94`

```
1c50 cmp   x27, #1
1c54 csinc x0, x27, xzr, hi        ; max(ad, 1)
1c58 bl    OPENSSL_malloc
1c5c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c60 mov   x22, x0
1c64 mov   x24, x0
1c68 mov   x25, x27
1c6c … read loop (x24 cursor, x25 left), short read -> b 1dec
```
Also GENERIC helpers for the later blocks: `blk_bnd0`, `blk_parts0` (no `u - 8 ≠ 0` needed),
`rb_congr`, `blkOk_congr`, `blk_apart`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem blk_bnd0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8 := by
  have hu8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with h | h
    · exfalso
      rw [BitVec.toNat_sub] at hb; simp only [BitVec.toNat_ofNat] at hb
      rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
    · exact h
  have hue : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hu8, ?_, hue⟩
  rw [hue] at hb; omega

theorem blk_parts0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    (∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a) ∧
    (∀ j, j < 8 → InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange u m (u - 8#64 + BitVec.ofNat 64 j)) := by
  obtain ⟨hu8, hun, hue⟩ := blk_bnd0 hb
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · unfold blk InRange at *; simp only at *; rw [hue]; omega
  · have e : (u - 8#64 + BitVec.ofNat 64 j).toNat = u.toNat - 8 + j := by
      rw [toNat_add_ofNat _ _ (by omega), hue]
    unfold blk InRange; simp only; rw [e, hue]; omega


end Q850.Seal
end

section
-- module Solutions.Q850V3.VecFrame
/-!
# q850 Task B: `do_vec`'s frame (`sp = p.sp - 0xf0`) under `WInv`

`do_vec` saves `x29, x30` at `sp + 0x90`, `x28, x27` at `+0xa0`, `x26, x25` at `+0xb0`,
`x24, x23` at `+0xc0`, `x22, x21` at `+0xd0`, `x20, x19` at `+0xe0`; `x29 = sp + 0x90`.
Ports of q788's `scr_q`, `rwN_q`, `wstp` from a `0x30`-byte frame to `0xf0`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem scr_vq {p : DrvArgs} (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (o i : Nat)
    (hoi : o + i < 0xf0) : DrvScratch p (vq p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow vq
  have := p.sp.isLt
  simp only [drvStackNeed] at hlo
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem vq_al {p : DrvArgs} (hal : p.sp.toNat % 16 = 0) (hlo : 0xf0 ≤ p.sp.toNat) :
    (vq p).toNat % 16 = 0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem vq_toNat {p : DrvArgs} (hlo : 0xf0 ≤ p.sp.toNat) : (vq p).toNat = p.sp.toNat - 0xf0 := by
  unfold vq; rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := p.sp.isLt; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF0
/-!
# q850 Task B: helpers for `do_vec`'s fields on flat states

`vst_self` (a state as a flat state), `vsaved_frame` (the saved registers after frame stores
below `0x90`), `vstr` (a 64/32-bit store into the frame), `vstpz` (`stp xzr, xzr, [x29, #off]`),
`vldr` (a load of a value known in both runs), frame read/write algebra.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem vsaved_frame {Y Y' : Bool → State} (hY : VSaved p s Y)
    (h : ∀ b c, 0x90 ≤ c → c + 8 ≤ 0xf0 →
      (Y' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (Y b).mem.read64 (vq p + BitVec.ofNat 64 c)) :
    VSaved p s Y' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hY
  exact ⟨fun b => (h b 0x90 (by omega) (by omega)).trans (a1 b),
    fun b => (h b 0x98 (by omega) (by omega)).trans (a2 b),
    fun b => (h b 0xa0 (by omega) (by omega)).trans (a3 b),
    fun b => (h b 0xa8 (by omega) (by omega)).trans (a4 b),
    fun b => (h b 0xb0 (by omega) (by omega)).trans (a5 b),
    fun b => (h b 0xb8 (by omega) (by omega)).trans (a6 b),
    fun b => (h b 0xc0 (by omega) (by omega)).trans (a7 b),
    fun b => (h b 0xc8 (by omega) (by omega)).trans (a8 b),
    fun b => (h b 0xd0 (by omega) (by omega)).trans (a9 b),
    fun b => (h b 0xd8 (by omega) (by omega)).trans (a10 b),
    fun b => (h b 0xe0 (by omega) (by omega)).trans (a11 b),
    fun b => (h b 0xe8 (by omega) (by omega)).trans (a12 b)⟩

theorem vq_apn (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (vq p + BitVec.ofNat 64 a) k (vq p + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := (vq p).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem x29_off (a : Nat) (off : BitVec 64) (h : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 a) :
    vq p + 0x90#64 + off = vq p + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, h]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecF3
/-!
# q850 Task B: the kind dispatch, `openv`'s end and `openvd`'s field `tl`

```
1fb8 cbz  w1, 0x2048          ; sealv: the field mt (VecF4)
1fbc mov  x22, xzr
1fc0 cmp  w1, #2
1fc4 b.ne 0x20cc              ; openv
1fc8 ldrb w9, [x10]           ; openvd: the field tl
1fcc cmp  w9, #0x3a
1fd0 b.ne 0x1e78
1fd4 ldrb w9, [x10, #1]!
1fd8 vdig0 (c = x9, A = x24); 1ff8 tl_loop; 2020 vdelim (c = x9)
203c str  w1, [sp, #68]
2040 stur x10, [x29, #-16]
2044 b    0x20d4
20cc str  w1, [sp, #68]       ; sealv, openv
20d0 mov  x24, xzr
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem fields_len : ∀ (n : Nat) (s : Bytes) (vs : List Nat) (r : Bytes),
    fields n s = some (vs, r) → vs.length = n
  | 0, s, vs, r, h => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, s, vs, r, h => by
    rw [fields] at h
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h; cases h
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
      rcases hk : fields n r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h; cases h
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [fields_len n r1 vs1 r2 hk]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLBlue
/-!
# q850 Task B: the pieces of the two `list` parses (`vr_list1`, `vr_list2`, `vr_tail`)

* (`vr_enter` is proved as `vr_enter_pf` in VecR0.)
* `vastepR`: one register instruction under `VAt` (`x29` kept).
* (`vl_call` is proved as `vl_call_pf` in VecLR.)
* (`vr_free` is proved as `vr_free_pf` in VecLT, with `(hnl : NLo o)`.)
* (`vr_ret0` is proved as `vr_ret0_pf` in VecR0.)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- One register instruction under `VAt`. -/
theorem vastepR (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5)
    (h : VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c
        (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = vq p := fun b => (hW.r b).sp
  refine xstepR htl o i Rf (vq p) pc' ps hdec ho h4 hi hcov hbase hnl hW.xi hW.pc
    (fun b => by rw [hx b, ← hsp b]) hpub hfl ?_
  intro hX
  have e : (fun b => ({ T b with regs := Rf b, sp := vq p, pc := pc', pstate := ps b } : State)) =
      (fun b => ({ T b with regs := Rf b, pc := pc', pstate := ps b } : State)) :=
    funext fun b => by rw [← hsp b]
  rw [e] at hX ⊢
  refine h ⟨hX, fun b => rfl, fun b => ?_, ⟨hW.sv.m90, hW.sv.m98, hW.sv.ma0, hW.sv.ma8, hW.sv.mb0,
    hW.sv.mb8, hW.sv.mc0, hW.sv.mc8, hW.sv.md0, hW.sv.md8, hW.sv.me0, hW.sv.me8⟩, hW.slotv, hW.kindm,
    fun b => (h29 b).trans (hW.x29 b)⟩
  have r := hW.r b
  exact ⟨r.sp, hz.hH.frame env _ _ _ _ _ (T b) _ r.inv
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (T b) _ r.einv ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩, r.lx, r.mf, r.pk, r.ek,
    fun x hx c hc => hz.hC.frame env _ _ (T b) _ (r.ck x hx c hc) (fun _ _ => ⟨rfl, rfl, rfl⟩),
    r.stdin, r.entries, r.fds, r.fd0, r.cle, r.osk⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLB
/-!
# q850 Task B: `LR`, the body's per-run state without `sp` (for `list`'s frame)

* `LR`: `VR` without the stack pointer; `lr_of_vr`, `vr_of_lr`.
* `lfv`: facts of the token's entry (live blocks, scratch, contexts, queue).
* `lr_mem` (GENERIC): `LR` survives a change of registers, `sp`, `pc`, flags, and of memory in
  the scratch stack or the body's blocks (permissions kept).
* `lr_call` (GENERIC): `LR` across an allocator call (`HeapCallPost` with a freed range inside
  the body's blocks, the allocator's invariant at the new blocks `Lx'`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {si : Nat} {s0 y : State} {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}

theorem lr_of_vr {w : State} (h : VR H E C env p si s0 y Lx O' Q' bb nn tt c w) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w :=
  ⟨h.inv, h.einv, h.lx, h.mf, h.pk, h.ek, h.ck, h.stdin, h.entries, h.fds, h.fd0, h.cle, h.osk⟩

theorem vr_of_lr {w : State} (h : LR H E C env p si s0 y Lx O' Q' bb nn tt c w) (hsp : w.sp = vq p) :
    VR H E C env p si s0 y Lx O' Q' bb nn tt c w :=
  ⟨hsp, h.inv, h.einv, h.lx, h.mf, h.pk, h.ek, h.ck, h.stdin, h.entries, h.fds, h.fd0, h.cle, h.osk⟩

/-- Facts of the token's entry. -/
theorem lfv (hz : VEnv k H E C env p s Y kind vs j) :
    (∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, DrvScratch p a → env.others a ∧ ¬ InImage a) ∧
    (∀ x ∈ p.ctxs, ∀ a, CtxObj x.q a → InLive p.L a) ∧
    (∀ a, InLive p.O a → InLive p.L a) := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  exact ⟨fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩,
    fun a ha => ⟨(dReg a (Or.inr ha)).1, env.others_offImage a (dReg a (Or.inr ha)).1⟩,
    fun x hx a ha => (ctxObj_live hz.hH (tokEntry_drvMem hz.he false) hx ha).1,
    fun a ⟨e, he, ha⟩ => ⟨e, dB.2.2.1 e he, ha⟩⟩

/-- GENERIC: `LR` survives a change of registers, `sp`, `pc`, flags and of memory in `F` (the scratch
stack or the body's blocks), permissions kept. -/
theorem lr_mem (hz : VEnv k H E C env p s Y kind vs j) {w w' : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive p.L a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ InLive Lx a)
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : w'.os = w.os) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, by rw [hos]; exact hr.stdin, by rw [hos]; exact hr.entries,
    fun fd h => by rw [hos]; exact hr.fds fd h, by rw [hos]; exact hr.fd0, hr.cle, by rw [hos]; exact hr.osk⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      by rw [hos], by rw [hos], by show w'.os.physMemAvail = w.os.physMemAvail; rw [hos], htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h).1
    · exact hL (Q850.Seal.inLive_r h)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact (hLo a (hO' a ha)).1 (hSc a h).1
      · exact (hLx a h).2.2 (hO' a ha)
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h).2.2, (hLx a h).1, (hLx a h).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h).2.2 (hCx x hx a ha)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLS
/-!
# q850 Task B: the specification side of `list` (capacities, credits, `listRest`/`lstoreRest`)

* `caps_succ`, `caps_one`, `lcap_succ`, `lcap_ge`, `caps_prefix`: `capsUpTo`'s doubling.
* `gr_phys`, `gr_bytes`, `gr_count`, `gr_size`: the credits of `growReqs 8 k` through `capsUpTo k`.
* `lcred_grow`: at a growth (`cnt = 0` or `lcap cnt = cnt`, `cnt < M`), the credits of
  `LCred p M` cover the live array and the new one; `lcred_mono`.
* `list_start`, `lr_step_c`, `lr_step_e`: `list`/`lstore` along the machine's loop.
-/

open ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q796

namespace Q850.Vec

theorem go_ne (k c f : Nat) : capsUpTo.go k c f ≠ [] := by
  cases f <;> simp only [capsUpTo.go] <;> (try split) <;> simp

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (h : l ≠ []) : (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => simp [List.getLast?_cons_cons]

theorem go_succ (k : Nat) (hk : 0 < k) : ∀ f c, 0 < c → k ≤ c * 2 ^ f →
    capsUpTo.go (k + 1) c (f + 1) =
      if (capsUpTo.go k c f).getLast? = some k then capsUpTo.go k c f ++ [2 * k]
      else capsUpTo.go k c f := by
  intro f
  induction f with
  | zero =>
    intro c hc hkc
    simp only [Nat.pow_zero, Nat.mul_one] at hkc
    simp only [capsUpTo.go]
    by_cases e : c = k
    · subst e; simp
    · have : k + 1 ≤ c := by omega
      simp [this, e, Ne.symm e]
  | succ f ih =>
    intro c hc hkc
    simp only [capsUpTo.go] at ih ⊢
    by_cases h1 : k ≤ c
    · by_cases e : c = k
      · subst e
        have h2 : ¬ c + 1 ≤ c := by omega
        have h3 : c + 1 ≤ 2 * c := by omega
        simp [h2, h3]
      · have : k + 1 ≤ c := by omega
        simp [h1, this, e, Ne.symm e]
    · have h2 : ¬ k + 1 ≤ c := by omega
      simp only [h1, h2, if_false]
      have hk2 : k ≤ 2 * c * 2 ^ f := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ f) 2, ← Nat.mul_assoc, Nat.mul_comm c 2] at hkc; exact hkc
      have := ih (2 * c) (by omega) hk2
      rw [this, getLast?_cons_ne c (go_ne k (2 * c) f)]
      split <;> simp

theorem caps_zero : capsUpTo 0 = [] := by simp [capsUpTo]

theorem caps_one : capsUpTo 1 = [4] := by decide

theorem caps_ne {k : Nat} (hk : 0 < k) : capsUpTo k ≠ [] := by
  unfold capsUpTo; rw [if_neg (by omega)]; exact go_ne _ _ _

theorem caps_last {k : Nat} (hk : 0 < k) : (capsUpTo k).getLast? = some (lcap k) := by
  unfold lcap
  cases h : (capsUpTo k).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (caps_ne hk)
  | some x => rfl

theorem caps_succ {k : Nat} (hk : 0 < k) :
    capsUpTo (k + 1) = if lcap k = k then capsUpTo k ++ [2 * k] else capsUpTo k := by
  have e1 : capsUpTo (k + 1) = capsUpTo.go (k + 1) 4 (k + 1 + 1) := by
    unfold capsUpTo; rw [if_neg (by omega)]
  have e2 : capsUpTo k = capsUpTo.go k 4 (k + 1) := by
    unfold capsUpTo; rw [if_neg (by omega)]
  have hp : k ≤ 4 * 2 ^ (k + 1) := by
    have := Nat.lt_two_pow_self (n := k); rw [Nat.pow_succ]; omega
  rw [e1, go_succ k hk (k + 1) 4 (by omega) hp, ← e2, caps_last hk]
  simp

theorem lcap_one : lcap 1 = 4 := by simp [lcap, caps_one]

theorem lcap_succ {k : Nat} (hk : 0 < k) : lcap (k + 1) = if lcap k = k then 2 * k else lcap k := by
  show ((capsUpTo (k + 1)).getLast?).getD 0 = _
  rw [caps_succ hk]
  by_cases e : lcap k = k
  · rw [if_pos e, if_pos e]; simp
  · rw [if_neg e, if_neg e]; rfl

theorem lcap_ge : ∀ k, 0 < k → k ≤ lcap k ∧ (lcap k = 4 ∨ lcap k = k ∨ 2 * k ≤ lcap k * 2) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [lcap_one]; omega
    · rw [lcap_succ hk]
      have := ih hk
      split <;> omega

theorem lcap_le {k : Nat} (hk : 0 < k) : k ≤ lcap k := (lcap_ge k hk).1

theorem caps_prefix {k k' : Nat} (h : k ≤ k') : capsUpTo k <+: capsUpTo k' := by
  induction k' with
  | zero => rw [Nat.le_zero.1 h]; exact List.prefix_refl _
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with h1 | h1
    · have := ih (by omega)
      rcases Nat.eq_zero_or_pos k' with rfl | hk
      · rw [Nat.le_zero.1 (by omega : k ≤ 0), caps_zero]; exact List.nil_prefix
      · rw [caps_succ hk]
        split
        · exact this.trans (List.prefix_append _ _)
        · exact this
    · rw [show k = k' + 1 by omega]; exact List.prefix_refl _

theorem lcap_mem {k : Nat} (hk : 0 < k) : lcap k ∈ capsUpTo k := by
  have := caps_last hk
  exact List.mem_of_getLast? this

/-! ## Credits -/

theorem gr_phys (k : Nat) :
    reqsPhys (growReqs 8 k) = ((capsUpTo k).map fun c => mallocPhysCost (8 * c)).sum := by
  unfold reqsPhys growReqs
  rw [List.map_map]
  generalize capsUpTo k = l
  suffices ∀ n, ((l.zipIdx n).map ((fun r : Req => mallocPhysCost r.size) ∘ fun x => ⟨8 * x.1, x.2 ≠ 0⟩)).sum
      = (l.map fun c => mallocPhysCost (8 * c)).sum from this 0
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]; rfl

theorem gr_bytes (k : Nat) :
    reqsBytes (growReqs 8 k) = ((capsUpTo k).map fun c => mapByteCost (8 * c)).sum := by
  unfold reqsBytes growReqs
  rw [List.map_map]
  generalize capsUpTo k = l
  suffices ∀ n, ((l.zipIdx n).map ((fun r : Req => mapByteCost r.size) ∘ fun x => ⟨8 * x.1, x.2 ≠ 0⟩)).sum
      = (l.map fun c => mapByteCost (8 * c)).sum from this 0
  induction l with
  | nil => intro n; rfl
  | cons a l ih => intro n; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]; rfl

theorem zsum : ∀ (l : List Nat) (n : Nat),
    ((l.zipIdx n).map fun x => 2 + if x.2 = 0 then 0 else 4).sum + (if n = 0 ∧ l ≠ [] then 4 else 0) =
      6 * l.length := by
  intro l
  induction l with
  | nil => intro n; simp
  | cons a l ih =>
    intro n
    have := ih (n + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    by_cases e : n = 0 <;> simp [e] at this ⊢ <;> omega

theorem gr_count (k : Nat) : reqsCount (growReqs 8 k) + (if capsUpTo k = [] then 0 else 4) =
    6 * (capsUpTo k).length := by
  have e : reqsCount (growReqs 8 k) = (((capsUpTo k).zipIdx 0).map fun x => 2 + if x.2 = 0 then 0 else 4).sum := by
    unfold reqsCount growReqs; rw [List.map_map]; congr 1; apply List.map_congr_left; intro x _
    by_cases h : x.2 = 0 <;> simp [mapCountCost, h]
  have := zsum (capsUpTo k) 0
  rw [e]; by_cases h : capsUpTo k = [] <;> simp [h] at this ⊢ <;> omega

theorem mem_le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.mem_cons] at h; simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

/-! ## `list` along the loop -/


end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLD
/-!
# q850 Task B: `list`'s frame, its protected bytes and its epilogue

`list` runs with `sp = spL p = vq p - 0x70` and saves `x29, x30, x28, …, x19` at `spL + 0x10 …`.
* `LSv`: the saved words (the caller's `x29`, the return address, `x28`…`x19`).
* `LP`: the bytes `list` must leave alone: `do_vec`'s frame outside the three cells, the body's
  blocks `Lx`, `main`'s loop-index slot; `lp_facts`.
* `lr_rw`: scratch bytes are read-write under `LR`.
* `lepi`: the epilogue `0x1003a4c`-`0x1003a68` back to the caller (`VAt` at `o + 4`, `LKeep`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vq_facts (hz : VEnv k H E C env p s Y kind vs j) :
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat + mainFrameSize ≤ 2 ^ 48 ∧
    (vq p).toNat = p.sp.toNat - 0xf0 ∧ (spL p).toNat = p.sp.toNat - 0x160 := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, hlo, -, -⟩ := stack_facts hd
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq := vq_toNat (p := p) (by simp only [drvStackNeed] at hlo; omega)
  refine ⟨hlo, h48, hq, ?_⟩
  unfold spL; rw [BitVec.toNat_sub, hq]; simp only [drvStackNeed] at hlo; simp; omega

/-- What the protected bytes are. -/
theorem lp_facts (hz : VEnv k H E C env p s Y kind vs j) {Lx : Live} {ca cn : Nat} {a : BitVec 64}
    (h : LP p Lx ca cn a) :
    (env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ (spL p).toNat + 0x70 ≤ a.toNat ∧
      a.toNat < p.sp.toNat + 0x100) ∨ InLive Lx a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨hLo, hSc, -, -⟩ := lfv hz
  rcases h with ⟨c, hc, -, rfl⟩ | h | h
  · have hsc : DrvScratch p (vq p + BitVec.ofNat 64 c) := by
      have := scr_vq (p := p) hlo c 0 (by omega); simpa using this
    have hn : (vq p + BitVec.ofNat 64 c).toNat = (vq p).toNat + c := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, drvStackNeed] at *; omega
    refine Or.inl ⟨(hSc _ hsc).1, (hSc _ hsc).2, fun hl => (hLo _ hl).1 (hSc _ hsc).1, ?_, ?_⟩ <;>
      rw [hn] <;> simp only [mainFrameSize, drvStackNeed] at * <;> omega
  · exact Or.inr h
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hd
    have hml := slot_mainLocals h48 h
    have ho : env.others a := (hreg a (Or.inl (locals_frame h48 hml))).1
    refine Or.inl ⟨ho, env.others_offImage a ho, fun hl => (hLo _ hl).1 ho, ?_, ?_⟩ <;>
      unfold slot InRange at h <;> rw [BitVec.toNat_add] at h <;>
      simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at * <;> omega

/-- Scratch bytes are read-write under `LR`. -/
theorem lr_rw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : DrvScratch p a) :
    IsRw w.mem a ∧ ¬ InImage a := by
  have ho := ((lfv hz).2.1 a ha).1
  have h1 := hr.pk a (Or.inl ho)
  have h2 := hz.hF.w.pv b a
  have h3 := (stack_facts (tokEntry_drvMem hz.he b)).1 a ha
  exact ⟨isRw_of_pv (h1.1.trans h2.1) (h1.2.trans h2.2) h3.1, h3.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLM
/-!
# q850 Task B: libc `free` under `XI`; `list`'s failure exit (`0x1003a40`-`0x1003a48`)

* `xfree`, `xfree_null` (GENERIC): libc `free(ptr)` of a live block / `free(NULL)` under `XI S`
  (as `Q804.New.gr_xrealloc`).
* `lblk_disj`, `lkeepC`, `lp_keepC`, `lsv_keepC`: what an allocator call from `list`'s frame keeps.
* `lfail`: `mov x0, x10; bl free; mov w0, wzr` and the epilogue, to the caller's failure
  continuation, the array's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The blocks `Lx` and `L2` are disjoint. -/
theorem lblk_disj (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) {a : BitVec 64}
    (ha : InLive Lx a) : ∀ e ∈ L2, ¬ InRange e.1 e.2 a := by
  have hl := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  rw [List.pairwise_append, List.pairwise_append] at hl
  obtain ⟨f, hf, hfa⟩ := ha
  intro e he hea
  exact hl.2.1.2.2 f hf e he a hfa hea

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLO
/-!
# q850 Task B: helpers for `list`'s array growth; the state `LS` at `0x1003a10`

* `exec_lsl3`, `rd64_eq`, `larr_move` (an array moved byte for byte), `lcap_bnd` (`lcap n < 2^48` from a
  live block), `lsv_congr'` (`LSv` needs only `[spL + 0x10, spL + 0x70)`).
* `LS`: the state at `0x1003a10` (`str x28, [x10, x22, lsl #3]`): the array `a` with room for
  `xs.length + 1` entries, `x28 = v` (the number), `x20 = tok + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem exec_lsl3 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 3), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLP
/-!
# q850 Task B: `list`'s array store (`0x1003a10`, `str x28, [x10, x22, lsl #3]`)

* `b_eq2c` (the `cmp w9, #','` flags), `lldbU` (`ldurb wd, [xn, #off]`), `tn3`.
* `lblk_byte`: a byte of the array block (address arithmetic, and it is read-write, not `others`,
  not in `Lx`); `lblk_off`: bytes of `others` or of `Lx` are off the block's entries.
* `lwB`: `LR` across a 64-bit store into the array block; `larr_snoc`.
* `lsto`: the store from `LS`, keeping `LR`, the protected bytes, `LSv`, giving `LArr (xs ++ [v])`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem shl3 (n : Nat) (h : n < 2 ^ 60) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLT
/-!
# q850 Task B: libc `free` of a body block from `do_vec`'s frame (`vr_free`, proved)

* `scr_belowV`, `vkeep`: what an allocator call from `do_vec`'s frame (`sp = vq p`) keeps.
* `vr_free_pf`: `bl free` with `x0 = a`, the first body block `lblk a m` (`free(NULL)` when `m = 0`),
  back at `o + 4` under `VAt` with the block's credits given back.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem scr_belowV (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64}
    (h : stackBelow p.stackLo (vq p) a) : DrvScratch p a := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  simp only [drvStackNeed] at hlo
  unfold DrvScratch stackBelow at *; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecR0a
/-!
# q850 Task B: facts at any body state and `TokPostM` after the body (`vtpm`)

* `vsq`, `vsq_live`: the slot's public entry and its context object.
* `vfr` (as Seal's `bfr`): the frame since the token's entry, permissions, thread pointer, stdin.
* `vglob` (as Seal's `b_glob`): the driver's globals kept.
* `vnext`: the token's public result after the body (blocks `N` of the queue's first use, queue
  `Q2`, credits `bb nn tt`, index `i'`, `c` bytes of standard input read).
* `vtpm` (as Seal's `tpm_fin`): `TokPostM` at `vnext` from `LR` at `N`, `p.O ++ N`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- The slot's public entry. -/
theorem vsq (hz : VEnv k H E C env p s Y kind vs j) :
    ∃ y, p.slots[vs.getD 0 0]? = some (some y) ∧ y ∈ p.ctxs ∧ Q850.Seal.sq p (vs.getD 0 0) = y.q := by
  have h := hz.hF.sok.2
  unfold entB at h
  split at h
  · rename_i y hy
    refine ⟨y, hy, ?_, by unfold Q850.Seal.sq; rw [hy]⟩
    unfold DrvArgs.ctxs
    exact List.mem_filterMap.2 ⟨some y, List.mem_of_getElem? hy, rfl⟩
  · exact absurd h (by decide)

theorem vsq_live (hz : VEnv k H E C env p s Y kind vs j) (b : Bool) :
    ∀ a, CtxObj (Q850.Seal.sq p (vs.getD 0 0)) a → InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨y, -, hy, hq⟩ := vsq hz
  rw [hq]
  exact fun a ha => ctxObj_live hz.hH (tokEntry_drvMem hz.he b) hy ha

/-- The frame since the token's entry. -/
theorem vfr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) :
    MemFrame (fun a => slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p si) a) (s b) w ∧
    PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) (s b) w ∧
    w.tpidrEl0 = (s b).tpidrEl0 ∧ w.os.fs.stdin = (s b).os.fs.stdin := by
  have hw := hz.hF.w
  have hos : (Y b).os = (s b).os := hw.os b
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, by rw [hr.stdin, hos]⟩
  · have h1 := hr.mf a (fun h => ha (Or.inr h))
    have h2 := hw.fr b a (fun h => by
      rcases h with h | h | h
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · have h1 := hr.pk a ha
    have h2 := hw.pv b a
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [hr.ek.1]; exact hw.tp b

/-- The driver's globals at a body state. -/
theorem vglob (hz : VEnv k H E C env p s Y kind vs j) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, KeptImg a → w.mem.read8 a = (s b).mem.read8 a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hn := Q850.Seal.bfp_not hz.hH hd (vsq_live hz b)
  refine ((vfr hz hr).1 a ?_).2.2
  rintro (h | h)
  · have h48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hl := slot_mainLocals h48 h
    have := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inl (locals_frame h48 hl))).1
    exact env.others_offImage a this ha.1
  · exact hn.2.1 a ha h

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecPS
/-!
# q850 Task B: the specification side (`vparse_eq`, `vparse_pf`) and the lists' credits (`vl_cred_pf`)

* `vBody kind r`: `parseTok`'s branch for `sealv:`/`openv:`/`openvd:` followed by `r`; `parse_v`.
* `vparse_eq`: from `VF`'s fields, `parseTok p.tok` is the two lists and the in-place tail after
  the cursor `j`; `vparse_pf` (VecRBlue's `vparse`).
* `lstore_list` (`lstore` = the parsed list's length), `lstore_le` (at most the commas + 1),
  `tok_split` (the token's requests begin with the two lists' growth), `vl_cred_pf` (VecLBlue's
  `vl_cred`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

theorem vlit_facts {p : DrvArgs} {kind : Nat} (hk : kind ≤ 2) (hpre : VPre p kind) :
    ∃ r, tokStr p = vlit kind ++ r := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · exact tokStr_pre (lit := litSealv) rfl (by decide) hpre
  · exact tokStr_pre (lit := litOpenv) rfl (by decide) hpre
  · exact tokStr_pre (lit := litOpenvd) rfl (by decide) hpre

theorem parse_v {p : DrvArgs} {kind : Nat} {r : Bytes} (hk : kind ≤ 2) (h : tokStr p = vlit kind ++ r) :
    parseTok p.tok = vBody kind r := by
  have h' : p.tok.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = vlit kind ++ r := h
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · unfold parseTok; rw [h']; rfl
  · unfold parseTok; rw [h']; rfl
  · unfold parseTok; rw [h']; rfl

theorem drop_vlit {kind : Nat} (hk : kind ≤ 2) (r : Bytes) :
    (vlit kind ++ r).drop (kwLen kind) = ascii ':' :: r := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem len3 {vs : List Nat} (h : vs.length = 3) : vs = [vs.getD 0 0, vs.getD 1 0, vs.getD 2 0] := by
  match vs, h with
  | [_, _, _], _ => rfl

theorem len2 {vs : List Nat} (h : vs.length = 2) : vs = [vs.getD 0 0, vs.getD 1 0] := by
  match vs, h with
  | [_, _], _ => rfl

theorem vbody_eq {kind : Nat} (hk : kind ≤ 2) {vs : List Nat} {r rest : Bytes}
    (hf : fields (nFields kind) (ascii ':' :: r) = some (vs, rest)) :
    vBody kind r = vRest kind vs rest := by
  have hl := fields_len _ _ _ _ hf
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl
  · have hf' : fields 3 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len3 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl
  · have hf' : fields 2 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len2 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl
  · have hf' : fields 3 (ascii ':' :: r) = some (vs, rest) := hf
    rw [len3 hl] at hf' ⊢
    simp only [vBody, vRest, hf', Option.bind_eq_bind, Option.bind_some]
    rcases list rest with _ | ⟨ads, r1⟩
    · rfl
    · simp only [Option.bind_some]
      rcases list r1 with _ | ⟨ios, r2⟩
      · rfl
      · simp only [Option.bind_some]
        rcases inplaceTail r2 with _ | ip <;> rfl

/-- **The parsed token**, from the fields. -/
theorem vparse_eq {p : DrvArgs} {kind : Nat} {vs : List Nat} {j : Nat} (hk : kind ≤ 2) (hpre : VPre p kind)
    (hspec : fields (nFields kind) ((tokStr p).drop (kwLen kind)) = some (vs, (tokStr p).drop j)) :
    parseTok p.tok = vRest kind vs ((tokStr p).drop j) := by
  obtain ⟨r, hr⟩ := vlit_facts hk hpre
  rw [parse_v hk hr]
  rw [hr, drop_vlit hk] at hspec
  rw [← hr] at hspec
  exact vbody_eq hk hspec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-! ## `lstore` -/

/-! ## The lists' credits -/

theorem lblk_le (a : BitVec 64) {A X : Nat} (h : A ≤ X) :
    Q850.Seal.costP (lblk a A) ≤ reqsPhys (growReqs 8 X) ∧
    Q850.Seal.costC (lblk a A) ≤ reqsCount (growReqs 8 X) ∧
    Q850.Seal.costB (lblk a A) ≤ reqsBytes (growReqs 8 X) := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp [lblk, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
  have hm : lcap A ∈ capsUpTo X := (caps_prefix h).subset (lcap_mem hA)
  have hl : lblk a A = [(a, 8 * lcap A)] := by simp [lblk, show A ≠ 0 by omega]
  rw [hl]
  refine ⟨?_, ?_, ?_⟩
  · rw [gr_phys]
    simpa [Q850.Seal.costP] using mem_le_sum (List.mem_map_of_mem (f := fun c => mallocPhysCost (8 * c)) hm)
  · have h1 := gr_count X
    have hne : capsUpTo X ≠ [] := fun e => by rw [e] at hm; simp at hm
    rw [if_neg hne] at h1
    have : 1 ≤ (capsUpTo X).length := by
      cases e : capsUpTo X with
      | nil => exact absurd e hne
      | cons _ _ => simp
    simp [Q850.Seal.costC, mapCountCost]; omega
  · rw [gr_bytes]
    simpa [Q850.Seal.costB] using mem_le_sum (List.mem_map_of_mem (f := fun c => mapByteCost (8 * c)) hm)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecLGlue
/-!
# q850 Task B: `vr_list1` from the pieces (`vr_enter`, `vastepR`, `vl_call_pf`, `vr_ret0`)

```
10030d4 sub x0, x29, #0x10        ; &cur
10030d8 sub x1, x29, #0x18        ; &adl
10030dc sub x2, x29, #0x20        ; &nad
10030e0 bl  list
10030e4 cbz w0, 0x1002e7c         ; return 0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vat_pc {si : Nat} {S : Secrets} {pc pc' : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : pc = pc') :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c W := h ▸ hW

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecL2
/-!
# q850 Task B: the second `list` (`vr_list2_pf`) and `VAt` helpers

* `vat_regs`: `VAt` after a register-only change (XI given, `x29` kept).
* `valdr`: `ldur xd, [x29, #off]` (`d ≤ 18`) of a frame word known in both runs under `VAt`.
* `larr_keepL`: a list array survives a change keeping its block's bytes.
* `vr_list2_pf`: `0x10030e8`-`0x10030f8` (`list(&cur, &iol, &nio)`); failure `0x1003134`: load `adl`,
  `free(adl)`, `b 0x1002e78`, `mov w0, wzr`, `vr_ret0_pf`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `VAt` after a register/`pc`/flags change. -/
theorem vat_regs (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc : BitVec 64}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (ps : Bool → PState) (hX : XI S (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }))
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5) :
    VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c
      (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) := by
  refine ⟨hX, fun b => rfl, fun b => ?_, ⟨hW.sv.m90, hW.sv.m98, hW.sv.ma0, hW.sv.ma8, hW.sv.mb0,
    hW.sv.mb8, hW.sv.mc0, hW.sv.mc8, hW.sv.md0, hW.sv.md8, hW.sv.me0, hW.sv.me8⟩, hW.slotv, hW.kindm,
    fun b => (h29 b).trans (hW.x29 b)⟩
  have r := hW.r b
  exact ⟨r.sp, hz.hH.frame env _ _ _ _ _ (T b) _ r.inv
      ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (T b) _ r.einv ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl⟩, r.lx, r.mf, r.pk, r.ek,
    fun x hx c hc => hz.hC.frame env _ _ (T b) _ (r.ck x hx c hc) (fun _ _ => ⟨rfl, rfl, rfl⟩),
    r.stdin, r.entries, r.fds, r.fd0, r.cle, r.osk⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecT1
/-!
# q850 Task B: stores into `do_vec`'s frame under `VAt` (`vat_store`, `vastr`)

* `vat_store` (GENERIC): `VAt` survives a memory change confined to `n ≤ 8` bytes at `vq + cc`
  (`cc + n ≤ 0x90`, apart from the kind's local `[68, 72)`), permissions kept, `XI` given.
* `vastr`: `str`/`stur` (`X64` or `W32`) of any value into such a frame cell.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem sp70_vq (p : DrvArgs) : p.sp + 0x70#64 = vq p + BitVec.ofNat 64 0x160 := by
  unfold vq
  rw [show BitVec.ofNat 64 0x160 = 0xf0#64 + 0x70#64 by rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **`VAt` across a store into the frame** (memory changed only at `[vq + cc, vq + cc + n)`). -/
theorem vat_store (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc pc' : BitVec 64}
    {Lx : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx p.O Q' bb nn tt c T) (cc n : Nat) (hn : n ≤ 8)
    (hcc : cc + n ≤ 0x90) (hk : cc + n ≤ 68 ∨ 72 ≤ cc) (m' : Bool → Memory)
    (hkeep : ∀ b x, Off x (vq p + BitVec.ofNat 64 cc) n → (m' b).read8 x = (T b).mem.read8 x)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hX : XI S (fun b => { T b with mem := m' b, pc := pc' })) :
    VAt H E C env p si kind s Y S pc' Lx p.O Q' bb nn tt c (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have ap : ∀ b (c' k' : Nat), c' < 2 ^ 32 → k' ≤ 8 → (c' + k' ≤ cc ∨ cc + n ≤ c') →
      ∀ i, i < k' → (m' b).read8 (vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i) =
        (T b).mem.read8 (vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i) :=
    fun b c' k' h1 h2 h3 i hi => hkeep b _ (vq_apn c' cc k' n h1 (by omega) h2 hn h3 i hi)
  refine ⟨hX, fun b => rfl, fun b => ?_, vsaved_frame hW.sv fun b c' h1 h2 =>
      read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 c' + BitVec.ofNat 64 i)
        (fun x ⟨i, hi, e⟩ => e ▸ ap b c' 8 (by omega) (by omega) (Or.inr (by omega)) i hi) _
        (fun i hi => ⟨i, hi, rfl⟩),
    fun b => ?_, fun b => ?_, hW.x29⟩
  · have hr := lr_of_vr (hW.r b)
    refine vr_of_lr (lr_mem hz hr (lfv hz).2.2.2 (F := fun a => ¬ Off a (vq p + BitVec.ofNat 64 cc) n)
      (fun a ha => Or.inl ?_) (fun a ha => ⟨(hpv b a).1, (hpv b a).2, hkeep b a (Classical.not_not.1 ha)⟩)
      (fun a => hpv b a) rfl rfl) (hW.r b).sp
    unfold Off at ha
    have e : vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 (a - (vq p + BitVec.ofNat 64 cc)).toNat = a := by
      bv_omega
    rw [← e]
    exact scr_vq hlo cc _ (by omega)
  · show (m' b).read64 _ = _
    rw [← hW.slotv b, sp70_vq]
    exact read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 0x160 + BitVec.ofNat 64 i)
      (fun x ⟨i, hi, e⟩ => e ▸ ap b 0x160 8 (by omega) (by omega) (Or.inr (by omega)) i hi) _
      (fun i hi => ⟨i, hi, rfl⟩)
  · show (m' b).read32 _ = _
    rw [← hW.kindm b]
    exact read32_congr (P := fun x => ∃ i, i < 4 ∧ x = vq p + BitVec.ofNat 64 68 + BitVec.ofNat 64 i)
      (fun x ⟨i, hi, e⟩ => e ▸ ap b 68 4 (by omega) (by omega) (by omega) i hi) _
      (fun i hi => ⟨i, hi, rfl⟩)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecT3
/-!
# q850 Task B: steps of `inplace_tail` (`vr_tail`) with abstract continuations

* `tldb` (`ldrb`), `tcbz` (`cbz w`), `tcne` (`cmp w, #imm; b.ne`): the continuation gets any `V`
  with the new registers and the same memory.
* `tail_fail` (`0x1003124`): free both list arrays, return 0.
* `tail_st` (`0x1003144`/`0x10035d8`): `str x20, [sp, #40]; str x22, [sp, #24]; stur wt, [x29, #-60]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem pc4 (o : Nat) : BitVec.ofNat 64 (0x1001000 + o) + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [← Nat.add_assoc]; exact (BitVec.ofNat_add ..).symm

theorem vq_al16 (hz : VEnv k H E C env p s Y kind vs j) : (vq p).toNat % 16 = 0 := by
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  have hal := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  rw [hq]; simp only [drvStackNeed] at hlo; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS1
/-!
# q850 Task B (vr_sec): `VAt` rebuilt from a later state, `VR` across `OPENSSL_malloc`

* `VFr p a`: the frame bytes `VAt` reads (`[vq, vq + 0xf0)` and `main`'s slot at `vq + 0x160`);
  `vfr_facts`: they are `others`, off the image, off `p.L`, at or above `vq`.
* `vat_of` (GENERIC): `VAt` at a later pair `V` from `VAt` at `U`, given `XI`, `pc`, `VR`, `x29`
  and the frame bytes `VFr` of `U`.
* `vr_mal` (GENERIC): `VR` across `OPENSSL_malloc` (`MalPost`), the block appended to `Lx`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vfr_facts (hz : VEnv k H E C env p s Y kind vs j) {a : BitVec 64} (h : VFr p a) :
    env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ (vq p).toNat ≤ a.toNat := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, -, -⟩ := lfv hz
  obtain ⟨c, hc, rfl⟩ := h
  have hn : (vq p + BitVec.ofNat 64 c).toNat = (vq p).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [mainFrameSize, drvStackNeed] at *
    omega
  rcases hc with hc | hc
  · have hs : DrvScratch p (vq p + BitVec.ofNat 64 c) := by
      have := scr_vq (p := p) hlo c 0 (by omega); simpa using this
    exact ⟨(hSc _ hs).1, (hSc _ hs).2, fun hl => (hLo _ hl).1 (hSc _ hs).1, by omega⟩
  · have hsl : slot p (vq p + BitVec.ofNat 64 c) := by
      unfold slot InRange
      rw [hn, BitVec.toNat_add, hq]
      simp only [BitVec.toNat_ofNat, mainFrameSize, drvStackNeed] at *
      omega
    rcases lp_facts hz (Lx := []) (ca := 0) (cn := 0) (Or.inr (Or.inr hsl)) with h1 | ⟨e, he, -⟩
    · exact ⟨h1.1, h1.2.1, h1.2.2.1, by omega⟩
    · simp at he

/-- **`VAt` at a later pair** from `VAt` at `U`. -/
theorem vat_of {si : Nat} {S S' : Secrets} {pc pc' : BitVec 64} {Lx Lx' O' O'' : Live}
    {Q' Q'' : List (BitVec 32)} {bb nn tt c bb' nn' tt' c' : Nat} {U V : Bool → State}
    (hU : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c U)
    (hX : XI S' V) (hpc : ∀ b, (V b).pc = pc')
    (hr : ∀ b, VR H E C env p si (s b) (Y b) Lx' O'' Q'' bb' nn' tt' c' (V b))
    (h29 : ∀ b, (V b).regs.read 29#5 = (U b).regs.read 29#5)
    (hfr : ∀ b a, VFr p a → (V b).mem.read8 a = (U b).mem.read8 a) :
    VAt H E C env p si kind s Y S' pc' Lx' O'' Q'' bb' nn' tt' c' V := by
  have h64 : ∀ b c, c + 8 ≤ 0xf0 ∨ (0x160 ≤ c ∧ c + 8 ≤ 0x168) →
      (V b).mem.read64 (vq p + BitVec.ofNat 64 c) = (U b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := VFr p) (fun a ha => hfr b a ha) _ (fun i hi =>
      ⟨c + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  refine ⟨hX, hpc, hr, vsaved_frame hU.sv fun b c h1 h2 => h64 b c (Or.inl h2), fun b => ?_,
    fun b => ?_, fun b => (h29 b).trans (hU.x29 b)⟩
  · rw [sp70_vq, h64 b 0x160 (Or.inr ⟨by omega, by omega⟩), ← sp70_vq]; exact hU.slotv b
  · rw [← hU.kindm b]
    exact read32_congr (P := VFr p) (fun a ha => hfr b a ha) _ (fun i hi =>
      ⟨68 + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

/-- **`VR` across `OPENSSL_malloc`**. -/
theorem vr_mal (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c req obl : Nat} {w v : State} {u : BitVec 64}
    (hr : VR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c w)
    (hp : Q850.Seal.MalPost H env (p.L ++ Lx) p.R bb nn tt p.stackLo req obl w u v) :
    VR H E C env p si (s b) (Y b) (Lx ++ [(u - 8#64, req + 8)]) p.O Q'
      (bb - mallocPhysCost (req + 8)) (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) c v := by
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hsp : ∀ a, stackBelow p.stackLo w.sp a → DrvScratch p a := fun a h => by
    rw [hr.sp] at h; exact scr_belowV hz h
  have nL : ∀ a, InLive p.L a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a :=
    fun a ha h => by
      rcases h with h | h | h | h | h
      · exact h.1 (Q850.Seal.inLive_l ha)
      · exact (hLo a ha).2 (heapStatic_image h)
      · exact (hLo a ha).1 (hSc a (hsp a h)).1
      · exact (hLo a ha).2 (errno_image h)
      · exact h
  have nE : ∀ a, ErrStatic a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a :=
    fun a ha h => by
      have hi := errStatic_image ha
      rcases h with h | h | h | h | h
      · exact h.2.2 hi
      · exact (Q850.Seal.errS_facts ha).1 h
      · exact (hSc a (hsp a h)).2 hi
      · exact (Q850.Seal.errS_facts ha).2 h
      · exact h
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.mf a ha
  have hfs : v.os.fs = w.os.fs := hp.os.2.1
  refine ⟨hp.sp.trans hr.sp, ?_, ?_, ?_, ?_, ?_, envKept_trans hr.ek hp.ek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.os.1.trans hr.osk.1, hp.os.2.2.2.1.trans hr.osk.2.1,
      hp.os.2.2.2.2.1.trans hr.osk.2.2.1, hp.os.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.os.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · rw [← List.append_assoc]; exact hp.inv
  · refine hz.hE.frame env p.O Q' w v hr.einv ⟨fun a ha => ?_, hp.ek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (nL a (hO' a ha))
  · intro e he a ha
    rcases List.mem_append.1 he with he | he
    · exact hr.lx e he a ha
    · rw [List.mem_singleton] at he; subst he
      obtain ⟨-, h1, h2, h3⟩ := hp.fresh.2.2.2.2 a ha
      exact ⟨fun h => h1 (Q850.Seal.inLive_l h), h2, h3⟩
  · refine memFrame_mono (memFrame_trans hr.mf hp.mf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl ⟨fun h' => h.1 (Q850.Seal.inLive_l h'), h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hsp a h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.pk a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.ek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.pk a (Or.inr (Q850.Seal.inLive_l ha))
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha => hkp a (nL a (hCx x hx a ha))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS2
/-!
# q850 Task B (vr_sec): `OPENSSL_malloc` under `VAt` (`vat_mal`)

* `vhooks`: the allocator hooks at any body state.
* `vat_mal` (GENERIC): `bl OPENSSL_malloc` at offset `obl` with `x0 = max m 1` under `VAt` with secrets
  `addMem drvSec M` (`M` inside the body's blocks): the continuation gets `VAt` at `obl + 4` with
  `blk u m` appended and its credits spent, `x0 = u`, `x19`-`x29` kept, the body's blocks' bytes
  kept, the size prefix, and `u`'s bounds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vhooks (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p (vs.getD 0 0) (s b) (Y b) Lx O' Q' bb nn tt c w) : OsslHooksOff w := by
  intro x hx
  have hdk := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.1 x hx
  have hk : KeptImg x := kept_in _ _ (by decide) x hx
  have hp := (vfr hz hr).2.1 x (Or.inr (Or.inl hk.1))
  exact ⟨isReadable_of_pv hp.1 hp.2 hdk.1, (vglob hz hr x hk).trans hdk.2⟩

/-- **`OPENSSL_malloc(max m 1)` under `VAt`**. -/
theorem vat_mal (hz : VEnv k H E C env p s Y kind vs j) {M : BitVec 64 → Prop} {Lx : Live}
    (hM : ∀ a, M a → InLive Lx a ∧ ¬ InImage a)
    {St : Bool → State → Prop} {Q : (Bool → State) → Prop} (htl : TokLike St)
    {obl : Nat} {offm : BitVec 64} (hm : Q850.Seal.MalCode obl offm)
    {Q' : List (BitVec 32)} {bb nn tt c m : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M)
      (BitVec.ofNat 64 (0x1001000 + obl)) Lx p.O Q' bb nn tt c W)
    (h0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 (max m 1)) (hm60 : m < 2 ^ 60)
    (hcred : mallocPhysCost (max m 1 + 8) ≤ bb ∧ mapCountCost (max m 1 + 8) ≤ nn ∧
      mapByteCost (max m 1 + 8) ≤ tt ∧ max m 1 + 8 ≤ p.R)
    (h : ∀ (u : BitVec 64) (U : Bool → State),
      VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M)
        (BitVec.ofNat 64 (0x1001000 + (obl + 4))) (Lx ++ [Q850.Seal.blk u m]) p.O Q'
        (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
        (tt - mapByteCost (max m 1 + 8)) c U →
      (∀ b, (U b).regs.read 0#5 = u ∧
        (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) ∧
        (∀ a, InLive Lx a ∨ VFr p a → (U b).mem.read8 a = (W b).mem.read8 a) ∧
        readLe (U b).mem (u - 8#64) 8 = max m 1) →
      8 ≤ u.toNat → u.toNat + m ≤ 2 ^ 48 → (u - 8#64).toNat = u.toNat - 8 →
      TReach k St U Q) :
    TReach k St W Q := by
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  refine Q850.Seal.mal_call hz.hH hz.hO htl hcl hm hW.xi hW.pc (fun b => (hW.r b).sp) hal
    (by rw [hq]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at *; omega)
    (by rw [hq]; simp only [mainFrameSize] at *; omega) h0
    (fun b => (hW.r b).inv) (fun a ha => ?_)
    (fun b a ha => ⟨(lr_rw hz (lr_of_vr (hW.r b)) (scr_belowV hz ha)).1,
      (lr_rw hz (lr_of_vr (hW.r b)) (scr_belowV hz ha)).2, (hSc a (scr_belowV hz ha)).1⟩)
    (fun a ha => Or.inl (Or.inr (scr_belowV hz ha)))
    (fun b => vhooks hz (lr_of_vr (hW.r b))) (fun a ha hs => ?_)
    ⟨by omega, hcred.2.2.2, hcred.1, hcred.2.1, hcred.2.2.1⟩ ?_
  · rcases ha with (⟨x, hx, hq'⟩ | h) | h
    · exact Or.inl (Q850.Seal.inLive_l (hCx x hx a hq'))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (Q850.Seal.inLive_r (hM a h).1)
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq'⟩ | h) | h
    · exact (hLo a (hCx x hx a hq')).2 hi
    · exact (hSc a h).2 hi
    · exact (hM a h).2 hi
  intro u U hXU hu0 hpost
  have hfr := (hpost false).fresh
  obtain ⟨hu8, hun, hue⟩ := Q850.Seal.u_bnd hfr.1 hfr.2.2.2.1
  have hU : ∀ b, VR H E C env p (vs.getD 0 0) (s b) (Y b) (Lx ++ [Q850.Seal.blk u m]) p.O Q'
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    vr_mal hz (hW.r b) (hpost b)
  -- what the call leaves alone
  have hkeep : ∀ b a, (InLive Lx a ∨ VFr p a) → (U b).mem.read8 a = (W b).mem.read8 a := by
    intro b a ha
    have hr := hW.r b
    refine ((hpost b).mf a fun h => ?_).2.2
    have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a :=
      fun a ⟨e, he, ha⟩ => ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
    rcases ha with ha | ha
    · obtain ⟨h1, h2, h3⟩ := hLx a ha
      rcases h with h | h | h | h | h
      · exact h.1 (Q850.Seal.inLive_r ha)
      · exact h2 (heapStatic_image h)
      · rw [hr.sp] at h; exact h1 (hSc a (scr_belowV hz h)).1
      · exact h2 (errno_image h)
      · exact h
    · obtain ⟨h1, h2, h3, h4⟩ := vfr_facts hz ha
      rcases h with h | h | h | h | h
      · exact h.2.1 h1
      · exact h2 (heapStatic_image h)
      · rw [hr.sp] at h; unfold stackBelow at h; omega
      · exact h2 (errno_image h)
      · exact h
  refine h u U (vat_of hW hXU (fun b => (hpost b).pc) hU
    (fun b => (hpost b).keep 29#5 (by decide) (by decide)) (fun b a ha => hkeep b a (Or.inr ha)))
    (fun b => ⟨(hpost b).x0, fun i h1 h2 => (hpost b).keep i h1 h2, fun a ha => hkeep b a ha,
      (hpost b).pre⟩) hu8 hun hue

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS3
/-!
# q850 Task B (vr_sec): a generic read loop with any `cbz` target and no `b` after it (`vrd_loop`)

As `Q850.Seal.rd_loop`, but the head's `cbz xR` goes to `o + offZ` (the ad loop of `do_vec` jumps
back to its store block) and the short exit is the fall-through at `o + 0x24` itself.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- One iteration from the head with `d < n` read: back to the head with `d + r` (`r > 0`), or the
short exit `b E` with standard input exhausted. -/
theorem vrd_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : VRLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n off d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    {W : Bool → State} (hX : XI (addMem S (InRange u d)) W) (hW : RLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ r (W' : Bool → State), 0 < r → d + r ≤ n → XI (addMem S (InRange u (d + r))) W' →
      RLHead o rC rR u sp0 n (d + r) J W' → TReach k St W' Q)
    (hshort : ∀ V : Bool → State, XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24))) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb⟩ := hc
  let Sd := addMem S (InRange u d)
  have pW : ∀ i : BitVec 5, ¬ Sd.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 0#64
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => 0#64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 4) hlo' (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [Q786.exec_movwzr _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 0#64).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 8) hlo' (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 0#64).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0xc) hlo' (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl read
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 readAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x10) hlo' (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := readAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) readAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine rd_call hio htl (afterClosed_addMem hcl _) hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d)
    (off + d) ra hra hrne (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) (fun a ha => Or.inl (hstkS a ha))
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro r U hr hrle hXU hU hUpc
  have hr63 : r < 2 ^ 63 := by rw [hr]; simp only [readCount, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJrd d r b _ (U b) (hJX b) hd hrle (hU b)
  have hXU' : XI (addMem S (InRange u (d + r))) U := xi_mono hXU (addMem_merge hun (by omega))
  let Sr := addMem S (InRange u (d + r))
  have pU : ∀ i : BitVec 5, ¬ Sr.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU'.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := nlA (o := o) (j := 0x14) hlo' (by omega); simpa using this) hXU' hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x18) hlo' (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := nlA (o := o) (j := 0x1c) hlo' (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt
  have hc : ConditionHolds .GT P1 = decide (0 < r) := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
  by_cases hr0 : 0 < r
  · refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_true hr0, if_pos rfl, pc_back o (by omega)]) pR7 ?_
    intro hY4
    exact hnext r _ hr0 (by omega) hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩
  · have hr00 : r = 0 := by omega
    refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7
      (BitVec.ofNat 64 (0x1001000 + (o + 0x24)))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0x20) hlo' (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_false hr0]
        simp only [Bool.false_eq_true, if_false]
        rw [pcA, Nat.add_assoc]) pR7 ?_
    intro hY4
    subst hr00
    refine hshort _ (xi_mono hY4 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by simpa using ha⟩) (fun _ => rfl) (fun _ => rfl)
      (fun b => by have := hJ7 b (BitVec.ofNat 64 (0x1001000 + (o + 0x24))); simpa using this)
      (fun b => ?_)
    have hlenW : (W false).os.fs.stdin.length = (W true).os.fs.stdin.length :=
      hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hr' : 0 = readCount (W false).os.fs.stdin (off + d) (n - d) := hr
    have hl0 : (W false).os.fs.stdin.length ≤ off + d := by
      simp only [readCount, maxRwCount] at hr'; omega
    have hsd : ((U b).os.fs.stdin) = (W b).os.fs.stdin := by
      obtain ⟨e, -, hos⟩ := (hU b).os
      rw [hos]; rfl
    show (U b).os.fs.stdin.length ≤ off + d
    rw [hsd]
    cases b
    · exact hl0
    · rw [← hlenW]; exact hl0

/-- The whole loop from its head with `d ≤ n` read: to `o + 0x28` with all `n` bytes read, or the
short exit `b E` (`d' < n` read, standard input exhausted). -/
theorem vrd_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : VRLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n off : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    (hdone : ∀ W : Bool → State, XI (addMem S (InRange u n)) W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o) + offZ) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q)
    (hshort : ∀ (d : Nat) (V : Bool → State), d < n → XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24))) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    ∀ d (W : Bool → State), d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + o) + offZ) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := nlA (o := o) (j := 0) hlo' (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · exact vrd_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJrd hX hW hdn
        (fun r W' hr hdr hX' hW' => ih (d + r) W' (by omega) hdr hX' hW')
        (fun V hXV hpc hsp hJ hst => hshort d V hdn hXV hpc hsp hJ hst)
    · exact ih d W (by omega) hd hX hW

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS4
/-!
# q850 Task B (vr_sec): the read loop under `VAt` (`vat_rd`)

* `lr_step` (GENERIC): `LR` across a step changing memory in scratch / the body's blocks, the
  operating system's file state only by standard input's offset.
* `vr_regs`, `vr_stdin`.
* `vat_rd` (GENERIC): `vrd_loop` from `VAt` at the loop head (`rC = u`, `rR = n`, the buffer
  inside the body's blocks) to `VAt` at `o + offZ` with the `n` bytes read and secret, or the short
  exit at `o + 0x24`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- GENERIC: `LR` across a step writing scratch or the body's blocks and moving standard input. -/
theorem lr_step (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c c' : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive p.L a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ InLive Lx a)
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0)
    (hos : w'.os.brk = w.os.brk ∧ w'.os.brkStart = w.os.brkStart ∧
      w'.os.physMemAvail = w.os.physMemAvail ∧ w'.os.sigActions = w.os.sigActions ∧
      w'.os.sigAltStack = w.os.sigAltStack ∧ w'.os.sigMask = w.os.sigMask ∧
      w'.os.sigPending = w.os.sigPending)
    (hfs : w'.os.fs.stdin = w.os.fs.stdin ∧ w'.os.fs.entries = w.os.fs.entries ∧
      ∀ fd, fd ≠ 0#64 → w'.os.fs.fds fd = w.os.fs.fds fd)
    (hfd0 : ∃ e, (Y b).os.fs.fds 0#64 = some e ∧
      w'.os.fs.fds 0#64 = some { e with offset := p.pos + c' })
    (hcle : p.pos + c' ≤ (Y b).os.fs.stdin.length) :
    LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c' w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, hfs.1.trans hr.stdin, hfs.2.1.trans hr.entries,
    fun fd h => (hfs.2.2 fd h).trans (hr.fds fd h), hfd0, hcle,
    ⟨hos.2.1.trans hr.osk.1, hos.2.2.2.1.trans hr.osk.2.1, hos.2.2.2.2.1.trans hr.osk.2.2.1,
      hos.2.2.2.2.2.1.trans hr.osk.2.2.2.1, hos.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      hos.1, hos.2.1, hos.2.2.1, htp⟩
    rcases hF a ha with h | h
    · exact ho (hSc a h).1
    · exact hL (Q850.Seal.inLive_r h)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact (hLo a (hO' a ha)).1 (hSc a h).1
      · exact (hLx a h).2.2 (hO' a ha)
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h).2.2, (hLx a h).1, (hLx a h).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h).2.2 (hCx x hx a ha)

/-- `VR` across a register / pc / flags change. -/
theorem vr_regs (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : VR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c w) (R : RegFile) (pc : BitVec 64)
    (ps : PState) :
    VR H E C env p si (s b) (Y b) Lx p.O Q' bb nn tt c { w with regs := R, pc := pc, pstate := ps } :=
  vr_of_lr (lr_mem hz (lr_of_vr hr) (lfv hz).2.2.2 (F := fun _ => False) (fun _ h => h.elim)
    (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl) hr.sp

/-- Standard input at a body state, `c` bytes on. -/
theorem vr_stdin (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) : StdinAt w (p.pos + c) := by
  obtain ⟨e, h1, h2⟩ := hr.fd0
  obtain ⟨e', h1', h2', h3', -⟩ := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hz.hF.w.os b, h1'] at h1
  cases h1
  exact ⟨_, h2, h2', h3', rfl⟩

/-- **The read loop under `VAt`**. -/
theorem vat_rd (hz : VEnv k H E C env p s Y kind vs j) {M : BitVec 64 → Prop} {Lx : Live}
    (hM : ∀ a, M a → InLive Lx a ∧ ¬ InImage a)
    {St : Bool → State → Prop} {Q : (Bool → State) → Prop} (htl : TokLike St)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : VRLCode o rC rR offZ offbl)
    (h29 : rC ≠ 29#5 ∧ rR ≠ 29#5)
    {Q' : List (BitVec 32)} {bb nn tt c n : Nat} {u : BitVec 64} (hun : u.toNat + n ≤ 2 ^ 48)
    (hbl : ∀ a, InRange u n a → InLive Lx a) {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M)
      (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c W)
    (hxc : ∀ b, (W b).regs.read rC = u) (hxr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 n)
    (hdone : ∀ V, VAt H E C env p (vs.getD 0 0) kind s Y
        (addMem (drvSec p false) (fun a => M a ∨ InRange u n a)) (BitVec.ofNat 64 (0x1001000 + o) + offZ)
        Lx p.O Q' bb nn tt (c + n) V →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR →
          (V b).regs.read i = (W b).regs.read i) ∧
        (V b).regs.read rC = u + BitVec.ofNat 64 n ∧
        (∀ a, ¬ InRange u n a → ¬ stackBelow p.stackLo (vq p) a → (V b).mem.read8 a = (W b).mem.read8 a) ∧
        readBytes (V b).mem u n = Q850.Seal.seg p (s b) c n) →
      TReach k St V Q)
    (hshort : ∀ (d : Nat) (V : Bool → State), d < n → VAt H E C env p (vs.getD 0 0) kind s Y
        (addMem (drvSec p false) (fun a => M a ∨ InRange u d a)) (BitVec.ofNat 64 (0x1001000 + (o + 0x24)))
        Lx p.O Q' bb nn tt (c + d) V → TReach k St V Q) :
    TReach k St W Q := by
  have hio := ChachaPolyCt.ioOk k hz.hk
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  have hblkF : ∀ b (w : State) c', VR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O Q' bb nn tt c' w →
      ∀ a, InRange u n a → IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := by
    intro b w c' hr a ha
    obtain ⟨e, he, hea⟩ := hbl a ha
    have hl := hz.hH.live env _ _ _ _ _ w hr.inv
    have h1 := (hl.2 _ (List.mem_append_right _ he)).2 a hea
    have h2 := hr.lx e he a hea
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1⟩
  have hsub : ∀ d r a, d + r ≤ n → InRange (u + BitVec.ofNat 64 d) r a → InRange u n a := by
    intro d r a h ha
    unfold InRange at *
    rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
  have hfrk : ∀ a, VFr p a → ¬ InRange u n a ∧ ¬ stackBelow p.stackLo (vq p) a := fun a ha =>
    ⟨fun h => (hblkF false (W false) c (hW.r false) a h).2.1 (vfr_facts hz ha).1,
      fun h => by have := (vfr_facts hz ha).2.2.2; unfold stackBelow at h; omega⟩
  let J : Nat → Bool → State → Prop := fun d b w =>
    VR H E C env p (vs.getD 0 0) (s b) (Y b) Lx p.O Q' bb nn tt (c + d) w ∧
    readBytes w.mem u d = Q850.Seal.seg p (s b) c d ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → w.regs.read i = (W b).regs.read i) ∧
    (∀ a, ¬ InRange u n a → ¬ stackBelow p.stackLo (vq p) a → w.mem.read8 a = (W b).mem.read8 a)
  refine vrd_loop hio htl hcl hc (u := u) (sp0 := vq p) (lo := p.stackLo) (n := n) (off := p.pos + c)
    (J := J) hal (by rw [hq]; simp only [drvStackNeed] at hlo; omega)
    (by rw [hq]; simp only [mainFrameSize] at h48; omega)
    (fun a ha => Or.inl (Or.inr (scr_belowV hz ha))) hun ?_ ?_ ?_ ?_ ?_ 0 W (Nat.zero_le _)
    (xi_mono hW.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩)
    ⟨hW.pc, fun b => (hW.r b).sp, fun b => by rw [hxc b, BitVec.add_zero],
      fun b => by rw [hxr b, Nat.sub_zero], fun b => ⟨by simpa using hW.r b, by simp [readBytes, Q850.Seal.seg],
        fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · -- registers
    intro d b w R' pc' ps hJ hR
    exact ⟨vr_regs hz hJ.1 R' pc' ps, hJ.2.1, fun i h1 h2 h3 h4 => (hR i h1 h2 h3 h4).trans
      (hJ.2.2.1 i h1 h2 h3 h4), hJ.2.2.2⟩
  · -- `read`'s preconditions
    intro d b w hJ hd
    refine ⟨by rw [Nat.add_assoc]; exact vr_stdin hz (lr_of_vr hJ.1), fun a ha => ?_, fun a ha => ?_⟩
    · exact lr_rw hz (lr_of_vr hJ.1) (scr_belowV hz ha)
    · have hm' := hsub d (n - d) a (by omega) ha
      obtain ⟨f1, f2, f3, -⟩ := hblkF b w _ hJ.1 a hm'
      exact ⟨f1, f3, fun hs => f2 (hSc a (scr_belowV hz hs)).1⟩
  · -- `read`'s effect
    intro d r b w v hJ hd hr hR
    obtain ⟨hr0, hbytes, hregs, hmem⟩ := hJ
    obtain ⟨e, he, hvos⟩ := hR.os
    have hlen : r ≤ w.os.fs.stdin.length - (p.pos + c + d) := by
      have := congrArg List.length hR.bytes
      rw [Q850.Seal.readBytes_len, List.length_take, List.length_drop] at this; omega
    have hwin : w.os.fs.stdin = (s b).os.fs.stdin := by rw [hr0.stdin, hz.hF.w.os b]
    have hYin : (Y b).os.fs.stdin = (s b).os.fs.stdin := by rw [hz.hF.w.os b]
    have hF : ∀ a, (InRange (u + BitVec.ofNat 64 d) r a ∨ stackBelow p.stackLo (vq p) a) →
        DrvScratch p a ∨ InLive Lx a := by
      intro a ha
      rcases ha with ha | ha
      · exact Or.inr (hbl a (hsub d r a (by omega) ha))
      · exact Or.inl (scr_belowV hz ha)
    have hkeep : ∀ a, ¬ InRange (u + BitVec.ofNat 64 d) r a → ¬ stackBelow p.stackLo (vq p) a →
        v.mem.read8 a = w.mem.read8 a := fun a h1 h2 =>
      (hR.mf a (by rintro (h | h); exact h1 h; exact h2 h)).2.2
    obtain ⟨e0, he0, hw0⟩ := hr0.fd0
    rw [hw0] at he; cases he
    refine ⟨vr_of_lr (lr_step hz (lr_of_vr hr0) hO' hF hR.mf (fun a => hR.pk a trivial) hR.ek.1
      (by rw [hvos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hvos]; exact ⟨rfl, rfl, fun fd hfd => by simp [FsState.setFd, hfd]⟩)
      ⟨e0, he0, by rw [hvos]; simp [FsState.setFd]; omega⟩
      (by rw [hYin]; rw [hwin] at hlen; have := hr0.cle; rw [hYin] at this; omega)) hR.sp, ?_,
      fun i h1 h2 h3 h4 => ((hR.keep i h1 h2).trans (hregs i h1 h2 h3 h4)), fun a h1 h2 => ?_⟩
    · show readBytes v.mem u (d + r) = Q850.Seal.seg p (s b) c (d + r)
      rw [readBytes_split, Q850.Seal.seg, take_drop_split, ← Q850.Seal.seg, ← hbytes, hR.bytes, hwin,
        Nat.add_assoc]
      congr 1
      refine readBytes_congr fun j hj => hkeep _ (fun h => ?_) (fun h => ?_)
      · unfold InRange at h
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
      · have hm' : InRange u n (u + BitVec.ofNat 64 j) := by
          unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
        exact (hblkF b w _ hr0 _ hm').2.1 (hSc _ (scr_belowV hz h)).1
    · refine (hkeep a (fun h => h1 ?_) h2).trans (hmem a h1 h2)
      exact hsub d r a (by omega) h
  · -- done
    intro V hXV hpc hsp hxc' hJ
    refine hdone V (vat_of hW (xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by
        rcases ha with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩) hpc (fun b => (hJ b).1)
      (fun b => (hJ b).2.2.1 29#5 (by decide) (by decide) (Ne.symm h29.1) (Ne.symm h29.2))
      (fun b a ha => (hJ b).2.2.2 a (hfrk a ha).1 (hfrk a ha).2)) fun b =>
      ⟨(hJ b).2.2.1, hxc' b, (hJ b).2.2.2, (hJ b).2.1⟩
  · -- short standard input
    intro d V hd hXV hpc hsp hJ _
    refine hshort d V hd (vat_of hW (xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by
        rcases ha with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩) hpc (fun b => (hJ b).1)
      (fun b => (hJ b).2.2.1 29#5 (by decide) (by decide) (Ne.symm h29.1) (Ne.symm h29.2))
      (fun b a ha => (hJ b).2.2.2 a (hfrk a ha).1 (hfrk a ha).2))

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS5
/-!
# q850 Task B (vr_sec): `exit(2)` at `0x100321c` under `VAt` (`vexit2`), `b` under `VAt` (`vjmp`)

```
221c mov w0, #2
2220 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `EnvKept` from the token's entry to a body state. -/
theorem vek (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) : EnvKept (s b) w := by
  have hw := hz.hF.w
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : EnvKept (s b) (Y b) := ⟨hw.tp b, fun a _ => hw.pv b a, fun a ha => by
    refine (hw.fr b a fun h => ?_).2.2
    have hi := frozen_image ha
    have hsl : slot p a → False := fun h =>
      env.others_offImage a (hreg a (Or.inl (locals_frame h48 (slot_mainLocals h48 h)))).1 hi
    rcases h with h | h | h
    · exact env.others_offImage a (hreg a (Or.inr h)).1 hi
    · exact hsl h
    · exact env.others_offImage a (hreg a (Or.inr h)).1 hi⟩
  exact envKept_trans e1 hr.ek

/-- **`exit(2)` at `0x100321c`** (short standard input). -/
theorem vexit2 (hz : VEnv k H E C env p s Y kind vs j)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) M) 0x100321c#64 Lx O' Q'
      bb nn tt c W) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hex := (ChachaPolyCt.startOk_and_exitOk_v2 k hz.hk).2
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, hO'⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  have hX := hW.xi
  have pW : ∀ i : BitVec 5, ¬ (addMem (drvSec p false) M).regs i →
      (W false).regs.read i = (W true).regs.read i := fun i hi => hX.low.1 i hi
  -- mov w0, #2
  let R5 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((2#16 : BitVec 16).zeroExtend 64)
  have pR5 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (2#16 : BitVec 16).zeroExtend 64)
    (fun _ => rfl)
  refine xstepR' htl 0x221c (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R5 0x1003220#64 rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x221c (by decide) (by decide)) hX
    (fun b => hW.pc b) (fun b => by rw [exec_movz32 _ _ _ rfl, hW.pc b]; rfl) pR5 ?_
  intro hX5
  -- bl exit
  let R6 : Bool → RegFile := fun b => (R5 b).write 30#5 0x1003224#64
  have pR6 := pubw (R := R5) pR5 30#5 (fun _ => 0x1003224#64) (fun _ => rfl)
  refine xstepR' htl 0x2220 (.bl 0x7f98#64) R6 exitAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2220 (by decide) (by decide)) hX5 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x1003220#64 : BitVec 64) + 4#64 = 0x1003224#64 by decide,
        show (0x1003220#64 : BitVec 64) + 0x7f98#64 = exitAddr by decide]) pR6 ?_
  intro hX6
  let Sr := addMem (drvSec p false) M
  let pp : PlainArgs Unit := { sec := { Sr with regs := fun i => Sr.regs i ∧ ¬ i = 0#5 }, stackLo := p.stackLo, arg := () }
  have hlowY := lowEq_pubRegs (fun i => i = 0#5) (fun i hi => by subst hi; rfl) hX6.low
  have hspW : ∀ b, (W b).sp = vq p := fun b => (hW.r b).sp
  refine xcall hex pp htl hX6 (fun _ => rfl) (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hal)
    0x1003224#64 (fun _ => rfl) (by decide) (by decide) (fun b => ?_) hlowY ?_
  · have hr := lr_of_vr (hW.r b)
    have hd := tokEntry_drvMem hz.he b
    have hdx := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfr := (vfr hz hr).1
    have hfp : ∀ a, ExitBytes a → ¬ (slot p a ∨ Q850.Seal.BFp env p (Q850.Seal.sq p (vs.getD 0 0)) a) := by
      intro a ha h
      obtain ⟨hi, hhs, her⟩ := exitBytes_facts ha
      have h48' : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 :=
        hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rcases h with h | h | h | h | h | h | h | h
      · exact env.others_offImage a (hreg a (Or.inl (locals_frame h48' (slot_mainLocals h48' h)))).1 hi
      · exact h.2.2 hi
      · exact hhs h
      · exact (hSc a h).2 hi
      · exact her h
      · exact Q850.Seal.exit_errS ha h
      · exact (hLo a (hO' a h)).2 hi
      · exact (hLo a (vsq_live hz b a h).1).2 hi
    have hek : EnvKept (s b) (W b) := vek hz hr
    have hev : ExitView (W b) := exitView_frame hdx hek hfr hfp
    refine ⟨hev, fun a ha hs => ?_, fun h => h.2 rfl, ?_⟩
    · obtain ⟨hi, -, -⟩ := exitBytes_facts ha
      rcases hs with (⟨x, hx, hq'⟩ | h) | h
      · exact (hLo a (hCx x hx a hq')).2 hi
      · exact (hSc a h).2 hi
      · exact hM a h hi
    · refine ⟨?_, ?_, fun a ha => ?_⟩
      · show p.stackLo.toNat + exitStackNeed ≤ (W b).sp.toNat
        rw [hspW b, hq]; simp only [exitStackNeed, drvStackNeed] at hlo ⊢; omega
      · show (W b).sp.toNat ≤ 2 ^ 48; rw [hspW b, hq]; simp only [mainFrameSize] at h48; omega
      · have ha' : stackBelow p.stackLo (vq p) a := by
          simpa [hspW b] using ha
        exact lr_rw hz hr (scr_belowV hz ha')
  · intro U _ hil hlowU hpost
    have hterm : ∀ b, Terminated (U b) := fun b => Or.inl ⟨_, (hpost b).2.2⟩
    have hnr : ∀ b, (U b).status ≠ .Running := fun b hr => by
      rcases hterm b with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hr] at hc <;> cases hc
    refine TReach.done (fun b => Or.inr (hterm b)) ⟨hil false, hil true, p, ?_,
      fun hr => absurd hr (hnr false), fun hr => absurd hr (hnr true), fun b hr => absurd hr (hnr b)⟩
    unfold drvSecOut
    rw [if_neg (hnr false)]
    refine lowEq_mono ?_ hlowU
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact ⟨h, by simp⟩
    · rcases hi with h | h
      · exact h
      · exact h

/-- `b off` under `VAt`. -/
theorem vjmp (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (off : BitVec 64)
    (hdec : decode (word o) = some (.b off)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o) + off) Lx O' Q' bb nn tt c V →
      TReach k St V Q) :
    TReach k St T Q :=
  vastepR hz htl o (.b off) (fun b => (T b).regs) _ (fun b => (T b).pstate) hdec ho h4 (by simp) rfl
    (fun _ _ => rfl) hnl hW (fun b => by rw [Q786.exec_b, hW.pc b]) (fun i hi => hW.xi.low.1 i hi)
    (fun hf => hW.xi.low.2.2.2.1 hf) (fun _ => rfl) fun hV => h _ hV

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS6
/-!
# q850 Task B (vr_sec): step lemmas under `VAt` with any secrets, abstract continuations; credits

* `vR`: a register-only instruction.
* `vL`: a load of a value common to both runs (any register but `x29`).
* `vSf`: a 64-bit store into `do_vec`'s frame (`cc + 8 ≤ 0x90`, off the kind's local), any value,
  secrets containing the scratch stack.
* `vSh`: a 64-bit store of a common value into the body's blocks.
* `CR p A R`: the credits left for the requests `R` once the body's blocks are `A` (with the queue's
  first use); `cr_pop`: one `OPENSSL_malloc`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- A register-only instruction under `VAt`, abstract continuation. -/
theorem vR (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile)
    (pc' : BitVec 64) (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hnl : NLo o)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h29 : ∀ b, (Rf b).read 29#5 = (T b).regs.read 29#5)
    (h : ∀ V, VAt H E C env p si kind s Y S pc' Lx O' Q' bb nn tt c V → (∀ b, (V b).regs = Rf b) →
      (∀ b, (V b).mem = (T b).mem) → (∀ b, (V b).pstate = ps b) → TReach k St V Q) :
    TReach k St T Q :=
  vastepR hz htl o i Rf pc' ps hdec ho h4 hi hcov hbase hnl hW hx hpub hfl h29 fun hV =>
    h _ hV (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- A load of a value common to both runs under `VAt`. -/
theorem vL (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : NLo o) (hd : (d == 31#5) = false) (hd29 : d ≠ 29#5)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true) (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx O' Q' bb nn tt c V →
      (∀ b, (V b).regs = (T b).regs.write d v) → (∀ b, (V b).mem = (T b).mem) → TReach k St V Q) :
    TReach k St T Q := by
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + o)) o w sz d addr ea (fun _ => v) hdec rfl ho h4 hd
    hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    hal hea hr hv ?_
  have hX := xi_regs' hW.xi (fun b => (T b).regs.write d v) (BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun i hi => by
      by_cases hid : i = d
      · subst hid; rw [rws, rws]
      · rw [rwn _ _ hid, rwn _ _ hid]; exact hW.xi.low.1 i hi)
  have hV := vat_regs hz hW _ _ (fun b => (T b).pstate) hX (fun b => rwn _ _ (Ne.symm hd29))
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

/-- A 64-bit store into `do_vec`'s frame under `VAt`, secrets containing the scratch stack. -/
theorem vSf (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (hS : ∀ a, DrvScratch p a → S.mem a)
    (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode) (cc : Nat) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hc8 : cc + 8 ≤ 0x90) (hk8 : cc + 8 ≤ 68 ∨ 72 ≤ cc)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (vq p + BitVec.ofNat 64 cc, none))
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx p.O Q' bb nn tt c V →
      (∀ b, (V b).regs = (T b).regs) →
      (∀ b, (V b).mem = (T b).mem.write64 (vq p + BitVec.ofNat 64 cc) (v b)) → TReach k St V Q) :
    TReach k St T Q := by
  obtain ⟨hlo, -, -, -⟩ := vq_facts hz
  have hrw : ∀ b i, cc + i < 0xf0 → IsRw (T b).mem (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) ∧
      ¬ InImage (vq p + BitVec.ofNat 64 cc + BitVec.ofNat 64 i) :=
    fun b i hi => lr_rw hz (lr_of_vr (hW.r b)) (scr_vq hlo cc i hi)
  have hst : ∀ b, StoreOk (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun b =>
    storeOk_of_off (fun i hi => (hrw b i (by omega)).1) (fun i hi => (hrw b i (by omega)).2)
  refine xstepStr htl o .X64 rt addr _ v hdec ho h4 hnl hW.xi hW.pc hal hea (fun b => (hst b).1) hv ?_
  have hX := xi_store64 hW.xi (vq p + BitVec.ofNat 64 cc) v (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst
    (Or.inr fun i hi => hS _ (scr_vq hlo cc i (by omega)))
  have hV := vat_store hz hW cc 8 (by omega) hc8 hk8 _ (fun b x hx => read8_write64_off _ _ _ _ hx)
    (fun b x => write64_pv (v b) (hst b).1 x) hX
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

/-- A 64-bit store of a common value into the body's blocks under `VAt`. -/
theorem vSh (hz : VEnv k H E C env p s Y kind vs j) {S : Secrets} {Lx : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx p.O Q' bb nn tt c T)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hv : ∀ b, (T b).readReg64 rt = v)
    (hin : ∀ i, i < 8 → InLive Lx (ea + BitVec.ofNat 64 i))
    (h : ∀ V, VAt H E C env p (vs.getD 0 0) kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx p.O Q'
        bb nn tt c V →
      (∀ b, (V b).regs = (T b).regs) → (∀ b, (V b).mem = (T b).mem.write64 ea v) →
      (∀ b, (V b).pstate = (T b).pstate) → TReach k St V Q) :
    TReach k St T Q := by
  have hblk : ∀ b a, InLive Lx a → IsRw (T b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ⟨e, he, hea⟩
    have hl := hz.hH.live env _ _ _ _ _ (T b) (hW.r b).inv
    exact (hl.2 _ (List.mem_append_right _ he)).2 a hea
  have hst : ∀ b, StoreOk (T b).mem ea 8 := fun b =>
    storeOk_of_off (fun i hi => (hblk b _ (hin i hi)).1) (fun i hi => (hblk b _ (hin i hi)).2.2)
  refine xstepStr htl o .X64 rt addr ea (fun _ => v) hdec ho h4 hnl hW.xi hW.pc hal hea
    (fun b => (hst b).1) hv ?_
  have hX := xi_store64 hW.xi ea (fun _ => v) (BitVec.ofNat 64 (0x1001000 + o) + 4#64) hst (Or.inl rfl)
  have hin' : ∀ a, ¬ Off a ea 8 → InLive Lx a := fun a ha => by
    unfold Off at ha
    have e : ea + BitVec.ofNat 64 (a - ea).toNat = a := by bv_omega
    rw [← e]; exact hin _ (by omega)
  refine h _ (vat_of hW hX (fun b => pc4 o) (fun b => vr_of_lr (lr_mem hz (lr_of_vr (hW.r b))
      (lfv hz).2.2.2 (F := fun a => ¬ Off a ea 8) (fun a ha => Or.inr (hin' a ha))
      (fun a ha => ⟨(write64_pv v (hst b).1 a).1, (write64_pv v (hst b).1 a).2,
        read8_write64_off _ _ _ _ (Classical.not_not.1 ha)⟩)
      (fun a => write64_pv v (hst b).1 a) rfl rfl) (hW.r b).sp)
    (fun b => rfl) (fun b a ha => read8_write64_off _ _ _ _ (Classical.byContradiction fun hn =>
      (hblk b a (hin' a hn)).2.1 (vfr_facts hz ha).1))) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- One `OPENSSL_malloc(max m 1)` of the requests. -/
theorem cr_pop {A : Live} {m : Nat} {R : List Req} (h : CR p A (oReq m :: R)) (u : BitVec 64) :
    CR p (A ++ [Q850.Seal.blk u m]) R ∧
    mallocPhysCost (max m 1 + 8) ≤ p.b - Q850.Seal.costP A ∧
    mapCountCost (max m 1 + 8) ≤ p.n - Q850.Seal.costC A ∧
    mapByteCost (max m 1 + 8) ≤ p.t - Q850.Seal.costB A ∧ max m 1 + 8 ≤ p.R := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [reqsPhys, reqsCount, reqsBytes, List.map_cons, List.sum_cons, oReq] at h1 h2 h3
  simp only [Bool.false_eq_true, if_false, Nat.add_zero] at h2
  refine ⟨⟨?_, ?_, ?_, fun r hr => h4 r (List.mem_cons_of_mem _ hr)⟩, by omega, by omega, by omega,
    h4 _ List.mem_cons_self⟩
  · rw [Q850.Seal.costP_snoc]; simp only [Q850.Seal.blk]; unfold reqsPhys; omega
  · rw [Q850.Seal.costC_snoc]; simp only [Q850.Seal.blk]; unfold reqsCount; omega
  · rw [Q850.Seal.costB_snoc]; simp only [Q850.Seal.blk]; unfold reqsBytes; omega

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS7
/-!
# q850 Task B (vr_sec): the credits of the body (`vcr0`), helpers

* `vtagR kind vs ios`: the requests after the iovec buffers (the tag, or `openv`'s array copy).
* `vcr0`: at the in-place test, `CR` for all the body's requests after the lists.
* `VK p L0 a`: the bytes the secrets phase keeps: the lists' blocks and the frame cells
  `[0x18, 0x20)`, `[0x28, 0x30)`, `[0x54, 0x58)`, `[0x60, 0x80)`.
* `vspal`, `vspea`, `vfpea`: addressing off `sp` and `x29` in `do_vec`'s frame.
* `vat_smono`: `VAt` with more secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vtok_reqs' (hk : kind ≤ 2) (ads ios : List Nat) (ip : Bool) :
    parsedReqs (vtok kind vs ads ios ip) = growReqs 8 ads.length ++ growReqs 8 ios.length ++
      (vtail (vs.getD 1 0) ads ios ip ++ vtagR kind vs ios) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;>
    simp [vtok, parsedReqs, parsedReqs.vecReqs, vtail, vtagR]

/-- **The body's credits** after the lists. -/
theorem vcr0 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {ip : Bool}
    {adl iol : BitVec 64} (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) :
    CR p (lsts adl iol ads ios) (vtail (vs.getD 1 0) ads ios ip ++ vtagR kind vs ios) := by
  obtain ⟨-, hnP, hnC, hnB, -, hsz, -⟩ := hz.he.2.2.2.2.1 false
  have ht : tokReqs p.tok = growReqs 8 ads.length ++ growReqs 8 ios.length ++
      (vtail (vs.getD 1 0) ads ios ip ++ vtagR kind vs ios) := by
    unfold tokReqs; rw [hp]; exact vtok_reqs' hz.hF.kle ads ios ip
  obtain ⟨a1, a2, a3⟩ := lblk_le adl (Nat.le_refl ads.length)
  obtain ⟨b1, b2, b3⟩ := lblk_le iol (Nat.le_refl ios.length)
  have eP : Q850.Seal.costP (lsts adl iol ads ios) =
      Q850.Seal.costP (lblk adl ads.length) + Q850.Seal.costP (lblk iol ios.length) := by
    simp [lsts, Q850.Seal.costP]
  have eC : Q850.Seal.costC (lsts adl iol ads ios) =
      Q850.Seal.costC (lblk adl ads.length) + Q850.Seal.costC (lblk iol ios.length) := by
    simp [lsts, Q850.Seal.costC]
  have eB : Q850.Seal.costB (lsts adl iol ads ios) =
      Q850.Seal.costB (lblk adl ads.length) + Q850.Seal.costB (lblk iol ios.length) := by
    simp [lsts, Q850.Seal.costB]
  refine ⟨?_, ?_, ?_, fun r hr => hsz r ?_⟩
  · refine Nat.le_trans ?_ hnP
    simp only [drvNeedPhys, drvReqs, ht, reqsPhys, List.map_append, List.sum_append] at a1 b1 ⊢
    rw [eP]; omega
  · refine Nat.le_trans ?_ hnC
    simp only [drvNeedCount, drvReqs, ht, reqsCount, List.map_append, List.sum_append] at a2 b2 ⊢
    rw [eC]; omega
  · refine Nat.le_trans ?_ hnB
    simp only [drvNeedBytes, drvReqs, ht, reqsBytes, List.map_append, List.sum_append] at a3 b3 ⊢
    rw [eB]; omega
  · unfold drvReqs; rw [ht]; exact List.mem_append_right _ (List.mem_append_right _ hr)

theorem vspal (hz : VEnv k H E C env p s Y kind vs j) {T : Bool → State} (hs : ∀ b, (T b).sp = vq p)
    (b : Bool) (off : BitVec 64) : checkAddrSPAligned (T b) (.Offset .sp off) = true := by
  simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
  show (((T b).sp &&& 0b1111#64) == 0#64) = true
  rw [hs b]; exact spAligned_of (vq_al16 hz)

theorem vspea {T : Bool → State} (hs : ∀ b, (T b).sp = vq p) (b : Bool) (cc : Nat) :
    evalAddrMode (T b) (.Offset .sp (BitVec.ofNat 64 cc)) = (vq p + BitVec.ofNat 64 cc, none) := by
  simp only [evalAddrMode, CpuState.readReg64]; rw [hs b]

theorem vfpea {T : Bool → State} (hs : ∀ b, (T b).regs.read 29#5 = vq p + 0x90#64) (b : Bool) (cc : Nat)
    (off : BitVec 64) (hoff : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 cc) :
    evalAddrMode (T b) (.UnscaledOffset (.gpr 29#5) off) = (vq p + BitVec.ofNat 64 cc, none) := by
  simp only [evalAddrMode, CpuState.readReg64]
  rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
  simp only [Bool.false_eq_true, if_false]
  rw [hs b, x29_off cc off hoff]

theorem vat_smono {si : Nat} {S S' : Secrets} {pc : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : S.Sub S') :
    VAt H E C env p si kind s Y S' pc Lx O' Q' bb nn tt c W :=
  ⟨xi_mono hW.xi h, hW.pc, hW.r, hW.sv, hW.slotv, hW.kindm, hW.x29⟩

/-- A frame byte at `vq + cc` (`cc < 0xf0`) is not in the body's blocks. -/
theorem vfr_nblk (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : VFr p a) :
    ¬ InLive Lx a := fun ⟨e, he, hea⟩ => (hr.lx e he a hea).2.1 (vfr_facts hz ha).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS8
/-!
# q850 Task B (vr_sec): bounds of the parsed sizes (`vbnds`)

Every parsed size (`nl`, `mt`/`tl`, the entries of both lists) is at most `maxLen = 2^40`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem digits_le (mx : Nat) : ∀ (s : Bytes) (x : Nat) (any : Bool) (v : Nat) (any' : Bool) (r : Bytes),
    digits mx x any s = some (v, any', r) → x ≤ mx → v ≤ mx
  | [], x, any, v, any', r, h, hx => by
    simp only [digits, Option.some.injEq, Prod.mk.injEq] at h; omega
  | b :: bs, x, any, v, any', r, h, hx => by
    simp only [digits] at h
    split at h
    · rename_i d _
      split at h
      · cases h
      · exact digits_le mx bs _ _ v any' r h (by omega)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega

theorem num_le {mx : Nat} {s : Bytes} {v : Nat} {r : Bytes} (h : num mx s = some (v, r)) : v ≤ mx := by
  unfold num at h
  split at h
  · rename_i x hd; simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ digits_le mx s 0 false x true [] hd (Nat.zero_le _)
  · rename_i x b bs hd
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ digits_le mx s 0 false x true _ hd (Nat.zero_le _)
    · cases h
  · cases h

theorem fields_le : ∀ (n : Nat) (s : Bytes) (vs : List Nat) (r : Bytes),
    fields n s = some (vs, r) → ∀ v ∈ vs, v ≤ maxLen
  | 0, s, vs, r, h => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; simp
  | n + 1, s, vs, r, h => by
    simp only [fields] at h
    rcases h1 : field maxLen s with _ | ⟨v, r1⟩
    · rw [h1] at h; cases h
    rw [h1] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    rcases h2 : fields n r1 with _ | ⟨vs', r2⟩
    · rw [h2] at h; cases h
    rw [h2] at h
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · unfold field at h1
      split at h1
      · split at h1
        · exact num_le h1
        · cases h1
      · cases h1
    · exact fields_le n r1 vs' r2 h2 w hw

theorem listRest_le : ∀ (f : Nat) (s : Bytes) (xs : List Nat) (r : Bytes),
    listRest f s = some (xs, r) → ∀ v ∈ xs, v ≤ maxLen
  | 0, s, xs, r, h => by simp [listRest] at h
  | f + 1, s, xs, r, h => by
    simp only [listRest] at h
    split at h
    · cases h
    · rename_i v b bs hn
      split at h
      · rcases hl : listRest f bs with _ | ⟨xs', r'⟩
        · rw [hl] at h; cases h
        rw [hl] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact num_le hn
        · exact listRest_le f bs xs' r' hl w hw
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro w hw; rw [List.mem_singleton] at hw; subst hw; exact num_le hn
    · rename_i v hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      intro w hw; rw [List.mem_singleton] at hw; subst hw; exact num_le hn

theorem list_le {s : Bytes} {xs : List Nat} {r : Bytes} (h : list s = some (xs, r)) :
    ∀ v ∈ xs, v ≤ maxLen := by
  match s, h with
  | [], h => simp [list] at h
  | b :: bs, h =>
    simp only [list] at h
    split at h
    · split at h
      · split at h
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
          · split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; simp
            · cases h
        · exact listRest_le _ _ _ _ h
      · cases h
    · cases h

theorem getD_le {m : Nat} : ∀ {xs : List Nat}, (∀ v ∈ xs, v ≤ m) → ∀ i, xs.getD i 0 ≤ m
  | [], _, i => by simp
  | x :: xs, h, 0 => by simpa using h x List.mem_cons_self
  | x :: xs, h, i + 1 => by
    simpa using getD_le (xs := xs) (fun v hv => h v (List.mem_cons_of_mem _ hv)) i

/-- **The parsed sizes are at most `maxLen`**. -/
theorem vbnds (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) :
    vs.getD 1 0 ≤ maxLen ∧ vs.getD 2 0 ≤ maxLen ∧ (∀ v ∈ ads, v ≤ maxLen) ∧ (∀ v ∈ ios, v ≤ maxLen) := by
  have hv := fields_le _ _ _ _ hz.hF.spec
  refine ⟨getD_le hv 1, getD_le hv 2, ?_⟩
  rw [vparse_eq hz.hF.kle hz.hF.pre hz.hF.spec] at hp
  unfold vRest at hp
  rcases h1 : list ((tokStr p).drop j) with _ | ⟨a1, r1⟩
  · rw [h1] at hp; cases hp
  rw [h1] at hp
  simp only [Option.bind_some] at hp
  rcases h2 : list r1 with _ | ⟨i1, r2⟩
  · rw [h2] at hp; cases hp
  rw [h2] at hp
  simp only [Option.bind_some] at hp
  rcases h3 : inplaceTail r2 with _ | ip'
  · rw [h3] at hp; cases hp
  rw [h3] at hp
  simp only [Option.map_some, Option.some.injEq] at hp
  have hk := hz.hF.kle
  have e : a1 = ads ∧ i1 = ios := by
    rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;>
      simp only [vtok, Tok.sealv.injEq, Tok.openv.injEq, Tok.openvd.injEq, true_and] at hp <;>
      exact ⟨hp.1, hp.2.1⟩
  rw [← e.1, ← e.2]
  exact ⟨list_le h1, list_le h2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS9
/-!
# q850 Task B (vr_sec): the nonce, `0x1003150` to `0x1003194` (`vs_nonce`)

```
2150 cmp   x21, #1
2154 csinc x0, x21, xzr, hi        ; max(nl, 1)
2158 bl    OPENSSL_malloc
215c cbz   x0, 22e4                ; exit(3): excluded
2160 mov   x20, x0
2164 str   x0, [sp, #56]           ; nb
2168 str   x21, [sp, #32]          ; nl
216c … read loop (x20 cursor, x21 left, done -> 2194), short read -> 2190 b 221c (exit(2))
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcN : Q850.Seal.MalCode 0x2158 0x2fc8#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem rcN : VRLCode 0x216c 20#5 21#5 0x28#64 0xbc0c#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem vtail_eq (n : Nat) (kind : Nat) (vs ads ios : List Nat) (ip : Bool) :
    vtail n ads ios ip ++ vtagR kind vs ios = oReq n :: vRA kind vs ads ios ip := by
  simp [vtail, vRA]

theorem cost3 (L : Live) (u : BitVec 64) (m bb nn tt : Nat) :
    bb - Q850.Seal.costP L - mallocPhysCost (max m 1 + 8) = bb - Q850.Seal.costP (L ++ [Q850.Seal.blk u m]) ∧
    nn - Q850.Seal.costC L - mapCountCost (max m 1 + 8) = nn - Q850.Seal.costC (L ++ [Q850.Seal.blk u m]) ∧
    tt - Q850.Seal.costB L - mapByteCost (max m 1 + 8) = tt - Q850.Seal.costB (L ++ [Q850.Seal.blk u m]) := by
  simp [Q850.Seal.costP_snoc, Q850.Seal.costC_snoc, Q850.Seal.costB_snoc, Q850.Seal.blk, Nat.sub_sub]

theorem pubR {S : Secrets} {R : Bool → RegFile}
    (h : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  by_cases e : i = d
  · subst e; rw [rws, rws]
  · rw [rwn _ _ e, rwn _ _ e]; exact h i hi

theorem rd64r (st : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    st.readReg64 (.gpr d) = st.regs.read d := by
  simp only [CpuState.readReg64, hd, Bool.false_eq_true, if_false]

theorem fc_keep {cc : Nat} {a : BitVec 64} (h : ¬ FC p cc a) (m : Memory) (v : BitVec 64) :
    (m.write64 (vq p + BitVec.ofNat 64 cc) v).read8 a = m.read8 a :=
  read8_write64_off _ _ _ _ (off_of_ne fun i hi e => h ⟨i, hi, e⟩)

theorem vq_inj {c d : Nat} (hc : c < 2 ^ 32) (hd : d < 2 ^ 32)
    (h : vq p + BitVec.ofNat 64 c = vq p + BitVec.ofNat 64 d) : c = d := by
  have h1 := congrArg BitVec.toNat h
  have := (vq p).isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

theorem vk_fc (hz : VEnv k H E C env p s Y kind vs j) {L0 : Live}
    (hL : ∀ a, InLive L0 a → ¬ env.others a) {cc : Nat}
    (hcc : cc = 0x20 ∨ cc = 0x30 ∨ cc = 0x38 ∨ cc = 0x48) {a : BitVec 64} (ha : VK p L0 a) :
    ¬ FC p cc a := by
  rintro ⟨i, hi, rfl⟩
  rcases ha with ha | ⟨c, hc, e⟩
  · exact hL _ ha (vfr_facts hz ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩).1
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
    have := vq_inj (by omega) (by omega) e
    omega

theorem vk_nsb (hz : VEnv k H E C env p s Y kind vs j) {L0 : Live}
    (hL : ∀ a, InLive L0 a → ¬ env.others a) {a : BitVec 64} (ha : VK p L0 a) :
    ¬ stackBelow p.stackLo (vq p) a := by
  intro hs
  rcases ha with ha | ⟨c, hc, rfl⟩
  · exact hL _ ha ((lfv hz).2.1 _ (scr_belowV hz hs)).1
  · have := (vfr_facts hz ⟨c, Or.inl (by omega), rfl⟩).2.2.2
    unfold stackBelow at hs; omega

theorem vk_nbuf (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L0 L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L0 ++ L2) O' Q' bb nn tt c w) {a : BitVec 64} (ha : VK p L0 a)
    {e : BitVec 64 × Nat} (he : e ∈ L2) : ¬ InRange e.1 e.2 a := by
  rcases ha with ha | ⟨c', hc, rfl⟩
  · exact lblk_disj hz hr ha e he
  · intro h
    exact (hr.lx e (List.mem_append_right _ he) _ h).2.1 (vfr_facts hz ⟨c', Or.inl (by omega), rfl⟩).1

theorem vk_frame {L0 : Live} {a : BitVec 64} (ha : VK p L0 a) : InLive L0 a ∨ VFr p a := by
  rcases ha with ha | ⟨c, hc, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨c, Or.inl (by omega), rfl⟩

theorem vblk_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat} (he : e ∈ Lx) :
    e.1.toNat + e.2 ≤ 2 ^ 48 ∧ ∀ a, InRange e.1 e.2 a → ¬ env.others a ∧ ¬ InImage a :=
  ⟨((hz.hH.live env _ _ _ _ _ w hr.inv).2 e (List.mem_append_right _ he)).1,
    fun a ha => ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2⟩⟩

theorem blk_nfc (hz : VEnv k H E C env p s Y kind vs j) {cc : Nat} (hcc : cc + 8 ≤ 0xf0) {a : BitVec 64}
    (ha : ¬ env.others a) : ¬ FC p cc a := by
  rintro ⟨i, hi, rfl⟩
  exact ha (vfr_facts hz ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩).1

/-- **The nonce**: `0x1003150` to `0x1003194`. -/
theorem vs_nonce (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W : Bool → State}
    (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ (nb : BitVec 64) (V : Bool → State),
      VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) (InRange nb (vs.getD 1 0)))
        0x1003194#64 (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]))
        (vs.getD 1 0) V →
      CR p (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) (vRA kind vs ads ios ip) →
      (∀ b, (V b).regs.read 19#5 = 0x1011000#64 ∧
        (V b).regs.read 24#5 = (if kind = 2 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64) ∧
        (V b).mem.read64 (vq p + BitVec.ofNat 64 0x38) = nb ∧
        (V b).mem.read64 (vq p + BitVec.ofNat 64 0x20) = BitVec.ofNat 64 (vs.getD 1 0) ∧
        readLe (V b).mem (nb - 8#64) 8 = max (vs.getD 1 0) 1 ∧
        readBytes (V b).mem nb (vs.getD 1 0) = Q850.Seal.seg p (s b) 0 (vs.getD 1 0) ∧
        (∀ a, VK p (lsts adl iol ads ios) a → (V b).mem.read8 a = (W b).mem.read8 a)) →
      8 ≤ nb.toNat → nb.toNat + vs.getD 1 0 ≤ 2 ^ 48 → (nb - 8#64).toNat = nb.toNat - 8 →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  obtain ⟨bn, -, -, -⟩ := vbnds hz hp
  simp only [maxLen] at bn
  have hcr := vcr0 hz hp (adl := adl) (iol := iol)
  rw [vtail_eq] at hcr
  have hV0 : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) (fun _ => False))
      (BitVec.ofNat 64 (0x1001000 + 0x2150)) (lsts adl iol ads ios) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios)) (p.n - Q850.Seal.costC (lsts adl iol ads ios))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios)) 0 W :=
    vat_smono (vat_pc hW.vl.va (by decide))
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩
  have rg := hW.vl.rg
  -- cmp x21, #1
  refine vR hz htl 0x2150 (.addSubImm .W64 .SUBS .xzr (.gpr 21#5) 1#12 false) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2150 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (vs.getD 1 0)) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2150 (by decide) (by decide)) hV0
    (fun b => by rw [exec_cmpi _ _ _ rfl, rg.x21 b, hV0.pc b, pc4]) (fun i hi => hV0.xi.low.1 i hi)
    (fun _ => rfl) (fun _ => rfl) fun V1 hV1 r1 m1 p1 => ?_
  -- csinc x0, x21, xzr, hi
  refine vR hz htl 0x2154 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 21#5) .xzr .HI)
    (fun b => (W b).regs.write 0#5 (BitVec.ofNat 64 (max (vs.getD 1 0) 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x2154 + 4))) (fun b => (V1 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2154 (by decide) (by decide)) hV1
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl, p1 b, r1 b, rg.x21 b, Q850.Seal.csinc_max _ (by omega),
        hV1.pc b, pc4])
    (pubR (R := fun b => (W b).regs) (fun i hi => hV0.xi.low.1 i hi) 0#5 _)
    (fun hf => hV1.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide), r1 b]) fun V2 hV2 r2 m2 _ => ?_
  -- bl OPENSSL_malloc
  obtain ⟨hcr1, cP, cC, cB, cR⟩ := cr_pop hcr 0#64
  refine vat_mal hz (M := fun _ => False) (fun _ h => h.elim) htl mcN hV2
    (fun b => by rw [r2 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun u U hU hUf hu8 hun hue => ?_
  have hcr2 : CR p (lsts adl iol ads ios ++ [Q850.Seal.blk u (vs.getD 1 0)]) (vRA kind vs ads ios ip) := by
    have := (cr_pop hcr u).1; exact this
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios) u (vs.getD 1 0) p.b p.n p.t
  rw [e1, e2, e3] at hU
  have hu0 : u ≠ 0#64 := fun e => by rw [e] at hu8; simp at hu8
  have hU0 : ∀ b, (U b).regs.read 0#5 = u := fun b => (hUf b).1
  have hUk : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
    fun b i h1 h2 => by
      rw [(hUf b).2.1 i h1 h2, r2 b, rwn _ _ (fun e => by subst e; simp at h1)]
  -- cbz x0 (not taken)
  refine vR hz htl 0x215c (.cbz .W64 false (.gpr 0#5) 0x188#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x215c + 4))) (fun b => (U b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x215c (by decide) (by decide)) hU
    (fun b => by rw [exec_cbz64 _ _ _ rfl, hU0 b, if_neg hu0, hU.pc b, pc4])
    (fun i hi => hU.xi.low.1 i hi) (fun hf => hU.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V3 hV3 r3 m3 _ => ?_
  -- mov x20, x0
  refine vR hz htl 0x2160 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 20#5 u) (BitVec.ofNat 64 (0x1001000 + (0x2160 + 4)))
    (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2160 (by decide) (by decide)) hV3
    (fun b => by rw [exec_movx _ _ _ rfl rfl, r3 b, hU0 b, hV3.pc b, pc4])
    (pubR (R := fun b => (U b).regs) (fun i hi => hU.xi.low.1 i hi) 20#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [r3 b, rwn _ _ (by decide)])
    fun V4 hV4 r4 m4 _ => ?_
  have hS : ∀ a, DrvScratch p a → (addMem (drvSec p false) (fun _ => False)).mem a :=
    fun a ha => Or.inl (Or.inr ha)
  -- str x0, [sp, #56]
  refine vSf hz hS htl 0x2164 (.gpr 0#5) (.Offset .sp 0x38#64) 0x38 (fun _ => u) rfl (by decide)
    (by decide) (Q850.Seal.nl_29 0x2164 (by decide) (by decide)) (by decide) (by decide) hV4
    (fun b => vspal hz (fun b => (hV4.r b).sp) b _) (fun b => vspea (fun b => (hV4.r b).sp) b 0x38)
    (fun b => by rw [rd64r _ _ rfl, r4 b, rwn _ _ (by decide), hU0 b]) fun V5 hV5 r5 m5 => ?_
  -- str x21, [sp, #32]
  have h21 : ∀ b, (V5 b).regs.read 21#5 = BitVec.ofNat 64 (vs.getD 1 0) := fun b => by
    rw [r5 b, r4 b, rwn _ _ (by decide), hUk b 21#5 (by decide) (by decide), rg.x21 b]
  refine vSf hz hS htl 0x2168 (.gpr 21#5) (.Offset .sp 0x20#64) 0x20
    (fun _ => BitVec.ofNat 64 (vs.getD 1 0)) rfl (by decide)
    (by decide) (Q850.Seal.nl_29 0x2168 (by decide) (by decide)) (by decide) (by decide) hV5
    (fun b => vspal hz (fun b => (hV5.r b).sp) b _) (fun b => vspea (fun b => (hV5.r b).sp) b 0x20)
    (fun b => by rw [rd64r _ _ rfl, h21 b]) fun V6 hV6 r6 m6 => ?_
  -- the read loop
  have hbl : ∀ a, InRange u (vs.getD 1 0) a → InLive (lsts adl iol ads ios ++ [Q850.Seal.blk u (vs.getD 1 0)]) a :=
    fun a ha => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      unfold Q850.Seal.blk InRange at *; simp only at *; rw [hue]; omega⟩
  refine vat_rd hz (M := fun _ => False) (fun _ h => h.elim) htl rcN (by decide) hun hbl hV6
    (fun b => by rw [r6 b, r5 b, r4 b, rws]) (fun b => by rw [r6 b, h21 b]) ?_ ?_
  · intro V hV hD
    rw [Nat.zero_add] at hV
    have hV' := vat_smono (S' := addMem (drvSec p false) (InRange u (vs.getD 1 0))) hV
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha =>
        ha.elim Or.inl (fun h => h.elim False.elim Or.inr)⟩
    refine h u V (vat_pc hV' (by decide)) hcr2 (fun b => ?_) hu8 hun hue
    obtain ⟨d1, d2, d3, d4⟩ := hD b
    have hk6 : ∀ a, ¬ InRange u (vs.getD 1 0) a → ¬ stackBelow p.stackLo (vq p) a →
        (V b).mem.read8 a = (V6 b).mem.read8 a := d3
    have hvq : ∀ c, c < 0xf0 → (vq p).toNat ≤ (vq p + BitVec.ofNat 64 c).toNat := fun c hc =>
      (vfr_facts hz ⟨c, Or.inl hc, rfl⟩).2.2.2
    have hnb : ∀ c, c < 0xf0 → ¬ InRange u (vs.getD 1 0) (vq p + BitVec.ofNat 64 c) := fun c hc h' =>
      (vfr_nblk hz (lr_of_vr (hV6.r b)) ⟨c, Or.inl hc, rfl⟩) (hbl _ h')
    have hfr : ∀ c, c + 8 ≤ 0xf0 → (V b).mem.read64 (vq p + BitVec.ofNat 64 c) =
        (V6 b).mem.read64 (vq p + BitVec.ofNat 64 c) := fun c hc =>
      read64_congr (P := fun a => ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 (c + i))
        (fun a ⟨i, hi, e⟩ => e ▸ hk6 _ (hnb _ (by omega)) (fun hs => by
          have := hvq (c + i) (by omega); unfold stackBelow at hs; omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
    have hr6 := lr_of_vr (hV6.r b)
    have hL : ∀ a, InLive (lsts adl iol ads ios) a → ¬ env.others a := fun a ⟨e, he, hea⟩ =>
      (hr6.lx e (List.mem_append_left _ he) a hea).2.1
    have hm2 : ∀ a, InLive (lsts adl iol ads ios) a ∨ VFr p a → (U b).mem.read8 a = (W b).mem.read8 a :=
      fun a ha => ((hUf b).2.2.1 a ha).trans (by rw [m2 b, m1 b])
    have hm6 : ∀ a, ¬ FC p 0x20 a → ¬ FC p 0x38 a → (V6 b).mem.read8 a = (U b).mem.read8 a :=
      fun a h1 h2 => by rw [m6 b, fc_keep h1, m5 b, fc_keep h2, m4 b, m3 b]
    obtain ⟨hbb, hbn⟩ := vblk_bnd hz hr6 (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨pp1, pp2⟩ := Q850.Seal.blk_parts0 hbb
    have hreg : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 20#5 → i ≠ 21#5 →
        (V b).regs.read i = (W b).regs.read i := fun i h1 h2 h3 h4 => by
      rw [d1 i h1 h2 h3 h4, r6 b, r5 b, r4 b, rwn _ _ h3, hUk b i h1 h2]
    refine ⟨(hreg 19#5 (by decide) (by decide) (by decide) (by decide)).trans (rg.x19 b),
      (hreg 24#5 (by decide) (by decide) (by decide) (by decide)).trans (rg.x24 b), ?_, ?_, ?_, d4,
      fun a ha => ?_⟩
    · rw [hfr 0x38 (by decide), m6 b, read64_write64_apart _ _ _ _ (vq_apn 0x38 0x20 8 8 (by decide)
        (by decide) (by decide) (by decide) (by decide)), m5 b, read64_write64_same]
    · rw [hfr 0x20 (by decide), m6 b, read64_write64_same]
    · rw [← (hUf b).2.2.2]
      refine readLe_congr fun i hi => ?_
      have hp1 := pp2 i hi
      have hno := (hbn _ hp1.1).1
      rw [hk6 _ hp1.2 (fun hs => hno ((lfv hz).2.1 _ (scr_belowV hz hs)).1),
        hm6 _ (blk_nfc hz (by decide) hno) (blk_nfc hz (by decide) hno)]
    · rw [hk6 a (vk_nbuf hz hr6 ha (List.mem_singleton_self _) ∘ pp1 a) (vk_nsb hz hL ha),
        hm6 a (vk_fc hz hL (Or.inl rfl) ha) (vk_fc hz hL (Or.inr (Or.inr (Or.inl rfl))) ha), hm2 a (vk_frame ha)]
  · intro d V hd hV
    refine vjmp hz htl 0x2190 0x8c#64 rfl (by decide) (by decide)
      (Q850.Seal.nl_29 0x2190 (by decide) (by decide)) hV fun V' hV' => ?_
    refine vexit2 hz (M := fun a => False ∨ InRange u d a) (fun a ha => ?_) (vat_pc hV' (by decide))
    rcases ha with h | h
    · exact h.elim
    · obtain ⟨e, he, hea⟩ := hbl a (by unfold InRange at *; omega)
      exact ((hV.r false).lx e he a hea).2.2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS10
/-!
# q850 Task B (vr_sec): memory glue for the array loops

* `KX p Lx D m' m`: `m'` agrees with `m` on the body's blocks `Lx` and the frame (`VFr`), off `D`.
* `ir_off`: `InRange (u + k) l` in `toNat` terms (no wrap).
* `off_nir`, `kw64`: a 64-bit store keeps the bytes off its 8-byte range.
* `kx_rd`: a change confined to new blocks `L2` and the stack below `vq` keeps `Lx` and the frame.
* `bf_congr`: a block's size prefix and bytes from agreement on `blk u n`.
* `ldisj`: two halves of the body's blocks are disjoint.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem inLive_app_l {A B : Live} {a : BitVec 64} (h : InLive A a) : InLive (A ++ B) a :=
  let ⟨e, he, hea⟩ := h; ⟨e, List.mem_append_left _ he, hea⟩

theorem inLive_app_r {A B : Live} {a : BitVec 64} (h : InLive B a) : InLive (A ++ B) a :=
  let ⟨e, he, hea⟩ := h; ⟨e, List.mem_append_right _ he, hea⟩

theorem ir_off {u a : BitVec 64} {k l : Nat} (h : u.toNat + k < 2 ^ 64) :
    InRange (u + BitVec.ofNat 64 k) l a ↔ (u.toNat + k ≤ a.toNat ∧ a.toNat < u.toNat + k + l) := by
  unfold InRange
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

theorem off_nir {ea a : BitVec 64} {n : Nat} (hn : ea.toNat + n ≤ 2 ^ 64) (h : ¬ InRange ea n a) :
    Off a ea n := by
  unfold Off
  unfold InRange at h
  rw [BitVec.toNat_sub]
  have := a.isLt
  have := ea.isLt
  by_cases h1 : ea.toNat ≤ a.toNat
  · rw [show 2 ^ 64 - ea.toNat + a.toNat = (a.toNat - ea.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem kw64 {ea : BitVec 64} (hn : ea.toNat + 8 ≤ 2 ^ 64) (m : Memory) (v : BitVec 64) {a : BitVec 64}
    (h : ¬ InRange ea 8 a) : (m.write64 ea v).read8 a = m.read8 a :=
  read8_write64_off _ _ _ _ (off_nir hn h)

/-- The bytes `ea + i` (`i < n`) are in `InRange ea n` (no wrap). -/
theorem ir_self {ea : BitVec 64} {n i : Nat} (hn : ea.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InRange ea n (ea + BitVec.ofNat 64 i) := by
  have := ea.isLt
  unfold InRange
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Two halves of the body's blocks are disjoint. -/
theorem ldisj (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {A B O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (A ++ B) O' Q' bb nn tt c w) {a : BitVec 64}
    (ha : InLive A a) (hb : InLive B a) : False :=
  let ⟨e, he, hea⟩ := hb; lblk_disj hz hr ha e he hea

/-- **A change confined to new blocks and the stack below `vq`** keeps the blocks and the frame. -/
theorem kx_rd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (Lx ++ L2) O' Q' bb nn tt c w) {R : BitVec 64 → Prop}
    (hR : ∀ a, R a → InLive L2 a) {m m' : Memory}
    (hk : ∀ a, ¬ R a → ¬ stackBelow p.stackLo (vq p) a → m'.read8 a = m.read8 a) (D : BitVec 64 → Prop) :
    KX p Lx D m' m := by
  intro a ha _
  refine hk a (fun hRa => ?_) (fun hs => ?_)
  · rcases ha with ha | ha
    · exact ldisj hz hr ha (hR a hRa)
    · exact vfr_nblk hz hr ha (inLive_app_r (hR a hRa))
  · rcases ha with ⟨f, hf, hfa⟩ | ha
    · exact (hr.lx f (List.mem_append_left _ hf) a hfa).2.1 ((lfv hz).2.1 _ (scr_belowV hz hs)).1
    · have := (vfr_facts hz ha).2.2.2
      unfold stackBelow at hs; omega

/-- A block's size prefix and bytes from agreement on `blk u n`. -/
theorem bf_congr {m m' : Memory} {u : BitVec 64} {n : Nat}
    (hb : (u - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48)
    (h : ∀ a, InRange (Q850.Seal.blk u n).1 (Q850.Seal.blk u n).2 a → m'.read8 a = m.read8 a) :
    readLe m' (u - 8#64) 8 = readLe m (u - 8#64) 8 ∧ readBytes m' u n = readBytes m u n := by
  obtain ⟨pp1, pp2⟩ := Q850.Seal.blk_parts0 hb
  obtain ⟨hu8, hun, hue⟩ := Q850.Seal.blk_bnd0 hb
  refine ⟨readLe_congr fun i hi => h _ (pp2 i hi).1, readBytes_congr fun i hi => h _ (pp1 _ ?_)⟩
  exact ir_self (by omega) hi

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS11
/-!
# q850 Task B (vr_sec): the ad loop's state (`AH`) and its glue

* `uA nl nb aa ads abs`: the user ranges after `abs.length` ad entries: the nonce, the ad iovec array
  `aa` (`16 * |ads|` bytes), and the entry blocks `abs.zip ads`.
* `vRB`: the requests after the ad entries.
* `AH … abs pc W0 V`: the pair with `abs.length` ad entries read, at `pc`; `W0` is the pair right after
  `aa`'s allocation (the bytes the loop keeps are compared with it).
* `zip_snoc`, `uA_snoc`, `ah_keep` (an iteration's memory change confined to `aa`'s cell `i` keeps the
  facts about entries `< i`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vRA_eq (kind : Nat) (vs ads ios : List Nat) (ip : Bool) :
    vRA kind vs ads ios ip = oReq (16 * ads.length) :: (ads.map oReq ++ vRB kind vs ios ip) := rfl

theorem zip_snoc {α β : Type} : ∀ (xs : List α) (ys : List β) (h : xs.length < ys.length) (u : α),
    (xs ++ [u]).zip ys = xs.zip ys ++ [(u, ys[xs.length])]
  | [], y :: ys, _, u => by simp
  | x :: xs, y :: ys, h, u => by
    simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.getElem_cons_succ]
    rw [zip_snoc xs ys (by simp at h; omega) u]

theorem uA_snoc (nl : Nat) (nb aa : BitVec 64) (ads : List Nat) (abs : List (BitVec 64))
    (h : abs.length < ads.length) (u : BitVec 64) :
    uA nl nb aa ads (abs ++ [u]) = uA nl nb aa ads abs ++ [(u, ads[abs.length])] := by
  simp only [uA, zip_snoc abs ads h u, List.append_assoc]

theorem oBlks_app (U V : List (BitVec 64 × Nat)) : oBlks (U ++ V) = oBlks U ++ oBlks V := by
  simp [oBlks]

theorem la_snoc (L : Live) (U : List (BitVec 64 × Nat)) (u : BitVec 64) (m : Nat) :
    L ++ oBlks (U ++ [(u, m)]) = (L ++ oBlks U) ++ [Q850.Seal.blk u m] := by
  simp [oBlks]

theorem secU_snoc {U : List (BitVec 64 × Nat)} {u : BitVec 64} {m : Nat} :
    (addMem (drvSec p false) (fun a => (∃ e ∈ U, InRange e.1 e.2 a) ∨ InRange u m a)).Sub
      (secU p (U ++ [(u, m)])) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ha.elim Or.inl fun h =>
    Or.inr (h.elim (fun ⟨e, he, hea⟩ => ⟨e, List.mem_append_left _ he, hea⟩)
      fun h => ⟨(u, m), List.mem_append_right _ (List.mem_singleton_self _), h⟩)⟩

theorem take_succ_sum (ads : List Nat) (i : Nat) (h : i < ads.length) :
    (ads.take (i + 1)).sum = (ads.take i).sum + ads[i] := by
  rw [List.take_succ, List.sum_append, List.getElem?_eq_getElem h]; simp

theorem drop_map_cons (ads : List Nat) (i : Nat) (h : i < ads.length) :
    (ads.drop i).map oReq = oReq ads[i] :: (ads.drop (i + 1)).map oReq := by
  rw [List.drop_eq_getElem_cons h]; rfl

theorem blk_mem_oBlks {U : List (BitVec 64 × Nat)} {e : BitVec 64 × Nat} (he : e ∈ U) :
    Q850.Seal.blk e.1 e.2 ∈ oBlks U := List.mem_map_of_mem he

/-- The secret user ranges are in the body's blocks, outside the image. -/
theorem secU_live (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U) O' Q' bb nn tt c w) {a : BitVec 64}
    (ha : ∃ e ∈ U, InRange e.1 e.2 a) : InLive (L ++ oBlks U) a ∧ ¬ InImage a := by
  obtain ⟨e, he, hea⟩ := ha
  have hm : Q850.Seal.blk e.1 e.2 ∈ L ++ oBlks U := List.mem_append_right _ (blk_mem_oBlks he)
  obtain ⟨hbb, -⟩ := vblk_bnd hz hr hm
  have hin := (Q850.Seal.blk_parts0 hbb).1 a hea
  exact ⟨⟨_, hm, hin⟩, (hr.lx _ hm a hin).2.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS12
/-!
# q850 Task B (vr_sec): what an ad-loop iteration keeps (`ah_keep`)

An iteration changes the body's blocks and the frame only in `aa`'s cell `i` (`[aa + 16 i, +16)`);
the facts about the kept bytes, the entries `< i` and their blocks carry over.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem tn_add {u : BitVec 64} {k : Nat} (h : u.toNat + k < 2 ^ 64) :
    (u + BitVec.ofNat 64 k).toNat = u.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem tn_add2 {u : BitVec 64} {k i : Nat} (h : u.toNat + k + i < 2 ^ 64) :
    (u + BitVec.ofNat 64 k + BitVec.ofNat 64 i).toNat = u.toNat + k + i := by
  rw [tn_add (by rw [tn_add (by omega)]; omega), tn_add (by omega)]

/-- The block of a user range in `L ++ oBlks U`. -/
theorem ur_live (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U) O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ U) {a : BitVec 64} (ha : InRange e.1 e.2 a) : InLive (L ++ oBlks U) a :=
  (secU_live hz hr ⟨e, he, ha⟩).1

theorem la_split (adl iol : BitVec 64) (ads ios : List Nat) (nl : Nat) (nb aa : BitVec 64)
    (abs : List (BitVec 64)) :
    lsts adl iol ads ios ++ oBlks (uA nl nb aa ads abs) =
      (lsts adl iol ads ios ++ oBlks [(nb, nl), (aa, 16 * ads.length)]) ++ oBlks (abs.zip ads) := by
  simp [uA, oBlks]

/-- **What an iteration keeps**. -/
theorem ah_keep (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol nb aa : BitVec 64}
    {abs : List (BitVec 64)}
    (hr : LR H E C env p si (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) O' Q' bb nn tt c w)
    (hlt : abs.length < ads.length)
    {m m' m0 : Memory}
    (hk : KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs))
      (InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16) m' m)
    (hkx : KX p (lsts adl iol ads ios ++ oBlks [(nb, vs.getD 1 0), (aa, 16 * ads.length)])
      (InRange aa (16 * ads.length)) m m0)
    (hpa : ∀ e (h : e < abs.length) (h' : e < ads.length),
      readLe m (abs[e] - 8#64) 8 = max ads[e] 1 ∧
      readBytes m abs[e] ads[e] = Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take e).sum) ads[e])
    (hae : ∀ e (h : e < abs.length) (h' : e < ads.length),
      m.read64 (aa + BitVec.ofNat 64 (16 * e)) = abs[e] ∧
      m.read64 (aa + BitVec.ofNat 64 (16 * e + 8)) = BitVec.ofNat 64 ads[e]) :
    KX p (lsts adl iol ads ios ++ oBlks [(nb, vs.getD 1 0), (aa, 16 * ads.length)])
      (InRange aa (16 * ads.length)) m' m0 ∧
    (∀ e (h : e < abs.length) (h' : e < ads.length),
      readLe m' (abs[e] - 8#64) 8 = max ads[e] 1 ∧
      readBytes m' abs[e] ads[e] = Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take e).sum) ads[e]) ∧
    (∀ e (h : e < abs.length) (h' : e < ads.length),
      m'.read64 (aa + BitVec.ofNat 64 (16 * e)) = abs[e] ∧
      m'.read64 (aa + BitVec.ofNat 64 (16 * e + 8)) = BitVec.ofNat 64 ads[e]) := by
  have hr' := la_split adl iol ads ios (vs.getD 1 0) nb aa abs ▸ hr
  have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hbA := (vblk_bnd hz hr (List.mem_append_right _ (blk_mem_oBlks hmA))).1
  obtain ⟨hu8, hun, hue⟩ := Q850.Seal.blk_bnd0 hbA
  simp only at hu8 hun hue
  have hD : ∀ a, InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16 a → InRange aa (16 * ads.length) a := by
    intro a ha
    rw [ir_off (by omega)] at ha
    unfold InRange; omega
  -- the first two user ranges' blocks are in the first half
  have hA0 : ∀ a, InRange aa (16 * ads.length) a →
      InLive (lsts adl iol ads ios ++ oBlks [(nb, vs.getD 1 0), (aa, 16 * ads.length)]) a := fun a ha =>
    ⟨_, List.mem_append_right _ (blk_mem_oBlks (e := (aa, 16 * ads.length)) (by simp)),
      (Q850.Seal.blk_parts0 hbA).1 a ha⟩
  refine ⟨fun a ha hn => ?_, fun e h h' => ?_, fun e h h' => ?_⟩
  · refine (hk a (ha.imp (fun h => (la_split adl iol ads ios (vs.getD 1 0) nb aa abs).symm ▸
      inLive_app_l h) id) fun hd => hn (hD a hd)).trans (hkx a ha hn)
  · have hme : (abs[e], ads[e]) ∈ abs.zip ads := by
      have := List.getElem_mem (l := abs.zip ads) (n := e) (by simp; omega)
      simpa using this
    have hmL : Q850.Seal.blk abs[e] ads[e] ∈ lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) :=
      List.mem_append_right _ (blk_mem_oBlks (e := (abs[e], ads[e])) (by simp [uA, hme]))
    have hbb := (vblk_bnd hz hr hmL).1
    have hc := bf_congr (m := m) (m' := m') hbb fun a ha => hk a (Or.inl ⟨_, hmL, ha⟩) fun hd =>
      ldisj hz hr' (hA0 a (hD a hd)) ⟨_, blk_mem_oBlks hme, ha⟩
    rw [hc.1, hc.2]; exact hpa e h h'
  · have hP : ∀ q, q + 8 ≤ 16 * abs.length → ∀ i, i < 8 →
        (InRange aa (16 * ads.length) (aa + BitVec.ofNat 64 q + BitVec.ofNat 64 i) ∧
        ¬ InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16 (aa + BitVec.ofNat 64 q + BitVec.ofNat 64 i)) := by
      intro q hq i hi
      have e1 := tn_add2 (u := aa) (k := q) (i := i) (by omega)
      refine ⟨?_, ?_⟩
      · unfold InRange; rw [e1]; omega
      · rw [ir_off (by omega), e1]; omega
    have hkp : ∀ a, (InRange aa (16 * ads.length) a ∧ ¬ InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16 a) →
        m'.read8 a = m.read8 a := fun a ⟨h1, h2⟩ =>
      hk a (Or.inl ((la_split adl iol ads ios (vs.getD 1 0) nb aa abs).symm ▸ inLive_app_l (hA0 a h1))) h2
    rw [read64_congr hkp _ (hP (16 * e) (by omega)), read64_congr hkp _ (hP (16 * e + 8) (by omega))]
    exact hae e h h'

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS13
/-!
# q850 Task B (vr_sec): the head of an ad-loop iteration (`va_head`)

From `AH … abs` at the loop head `0x10031dc` (`i = |abs| < |ads|`): `ldr x22, [x21, x26, lsl #3]`
(`ads[i]`), `max ads[i] 1`, `OPENSSL_malloc` (block `u`), `mov x23, x0; mov x25, x0; cbz x0`, the read loop
of `ads[i]` bytes into `u` (short input: `exit(2)`), to `0x10031c0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcA : Q850.Seal.MalCode 0x21e8 0x2f38#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem rcA : VRLCode 0x21f8 25#5 22#5 0xffffffffffffffc8#64 0xbb80#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem lx_rw (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {a : BitVec 64} (ha : InLive Lx a) :
    IsRw w.mem a :=
  let ⟨e, he, hea⟩ := ha
  (((hz.hH.live env _ _ _ _ _ w hr.inv).2 e (List.mem_append_right _ he)).2 a hea).1

/-- A user range's bytes are in its block. -/
theorem ur_in (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U) O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ U) {a : BitVec 64} (ha : InRange e.1 e.2 a) : InLive (oBlks U) a :=
  ⟨_, blk_mem_oBlks he, (Q850.Seal.blk_parts0
    (vblk_bnd hz hr (List.mem_append_right _ (blk_mem_oBlks he))).1).1 a ha⟩

/-- The ad list's entry `i`, read from a memory agreeing with `w0` on the lists' blocks. -/
theorem ah_arr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) {i : Nat}
    (hi : i < ads.length) {m w0 : Memory}
    (hm : ∀ a, InLive (lsts adl iol ads ios) a → m.read8 a = w0.read8 a) (harr : LArr w0 adl ads) :
    m.read64 (adl + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ads[i] ∧
      RwN w.mem (adl + BitVec.ofNat 64 (8 * i)) 8 := by
  have hn : ads.length ≠ 0 := by omega
  have he : (adl, 8 * lcap ads.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have hc := lcap_le (Nat.pos_of_ne_zero hn)
  have hin : ∀ q, q < 8 → InRange adl (8 * lcap ads.length) (adl + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 q) :=
    fun q hq => by
      have e := tn_add2 (u := adl) (k := 8 * i) (i := q) (by omega)
      unfold InRange; rw [e]; constructor <;> omega
  refine ⟨?_, fun q hq => lx_rw hz hr (inLive_app_l ⟨_, he, hin q hq⟩)⟩
  rw [read64_congr (P := fun a => InLive (lsts adl iol ads ios) a) hm _ fun q hq => ⟨_, he, hin q hq⟩]
  exact harr i hi

/-- **The head of an ad-loop iteration**. -/
theorem va_head (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa : BitVec 64} {abs : List (BitVec 64)} {W0 V : Bool → State}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (hA : AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x10031dc#64 W0 V)
    (hlt : abs.length < ads.length)
    (h21 : ∀ b, (V b).regs.read 21#5 = adl) (h26 : ∀ b, (V b).regs.read 26#5 = BitVec.ofNat 64 abs.length)
    (hrd : ∀ b, (V b).mem.read64 (adl + BitVec.ofNat 64 (8 * abs.length)) = BitVec.ofNat 64 ads[abs.length] ∧
      RwN (V b).mem (adl + BitVec.ofNat 64 (8 * abs.length)) 8)
    (h : ∀ (u : BitVec 64) (V8 : Bool → State),
      VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uA (vs.getD 1 0) nb aa ads abs ++ [(u, ads[abs.length])])) 0x10031c0#64
        (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk u ads[abs.length]])
        p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (vs.getD 1 0 + (ads.take abs.length).sum + ads[abs.length]) V8 →
      CR p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk u ads[abs.length]])
        ((ads.drop (abs.length + 1)).map oReq ++ vRB kind vs ios ip) →
      (∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 22#5 → r ≠ 23#5 → r ≠ 25#5 →
          (V8 b).regs.read r = (V b).regs.read r) ∧
        (V8 b).regs.read 23#5 = u ∧
        KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) (fun _ => False)
          (V8 b).mem (V b).mem ∧
        readLe (V8 b).mem (u - 8#64) 8 = max ads[abs.length] 1 ∧
        readBytes (V8 b).mem u ads[abs.length] =
          Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take abs.length).sum) ads[abs.length]) →
      8 ≤ u.toNat → u.toNat + ads[abs.length] ≤ 2 ^ 48 → (u - 8#64).toNat = u.toNat - 8 →
      TReach k (fun b => TokStop (s b)) V8 (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have bl : ads[abs.length] ≤ 2 ^ 40 := by
    have := (vbnds hz hp).2.2.1 _ (List.getElem_mem hlt); simpa [maxLen] using this
  have hn48 : 8 * ads.length ≤ 2 ^ 48 := by
    have hn : ads.length ≠ 0 := by omega
    have he : (adl, 8 * lcap ads.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
    have hb := (vblk_bnd hz (lr_of_vr (hA.va.r false)) (List.mem_append_left _ he)).1
    simp only at hb
    have := lcap_le (Nat.pos_of_ne_zero hn); omega
  have hcr := hA.cr
  rw [drop_map_cons _ _ hlt, List.cons_append] at hcr
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr 0#64
  have hV0 := vat_pc hA.va (show (0x10031dc#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x21dc) by decide)
  -- ldr x22, [x21, x26, lsl #3]
  refine vL hz htl 0x21dc .W64 .X64 22#5 (.RegOffset (.gpr 21#5) (.gpr 26#5) .UXTX 3)
    (adl + BitVec.ofNat 64 (8 * abs.length)) (BitVec.ofNat 64 ads[abs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x21dc (by decide) (by decide)) rfl (by decide) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, extendVal]
      rw [if_neg (by decide), if_neg (by decide), h21 b, h26 b, shl3 _ (by omega)])
    (fun b => canRead_rw (hrd b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hrd b).1)
    fun V1 hV1 r1 m1 => ?_
  -- cmp x22, #1
  refine vR hz htl 0x21e0 (.addSubImm .W64 .SUBS .xzr (.gpr 22#5) 1#12 false) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x21e0 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 ads[abs.length]) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21e0 (by decide) (by decide)) hV1
    (fun b => by rw [exec_cmpi _ _ _ rfl, r1 b, rws, hV1.pc b, pc4]) (fun i hi => hV1.xi.low.1 i hi)
    (fun _ => rfl) (fun _ => rfl) fun V2 hV2 r2 m2 p2 => ?_
  -- csinc x0, x22, xzr, hi
  refine vR hz htl 0x21e4 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 22#5) .xzr .HI)
    (fun b => (V2 b).regs.write 0#5 (BitVec.ofNat 64 (max ads[abs.length] 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x21e4 + 4))) (fun b => (V2 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21e4 (by decide) (by decide)) hV2
    (fun b => by
      have hx : (V2 b).regs.read 22#5 = BitVec.ofNat 64 ads[abs.length] := by rw [r2 b, r1 b, rws]
      rw [exec_csincz _ _ _ _ rfl rfl, p2 b, hx, Q850.Seal.csinc_max _ (by omega), hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 0#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 _ => ?_
  -- bl OPENSSL_malloc
  refine vat_mal hz (M := fun a => ∃ e ∈ uA (vs.getD 1 0) nb aa ads abs, InRange e.1 e.2 a)
    (fun a h => secU_live hz (lr_of_vr (hV3.r false)) h) htl mcA hV3
    (fun b => by rw [r3 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun u U hU hUf hu8 hun hue => ?_
  have hcr2 := (cr_pop hcr u).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) u
    ads[abs.length] p.b p.n p.t
  rw [e1, e2, e3] at hU
  have hu0 : u ≠ 0#64 := fun e => by rw [e] at hu8; simp at hu8
  have hU0 : ∀ b, (U b).regs.read 0#5 = u := fun b => (hUf b).1
  -- mov x23, x0
  refine vR hz htl 0x21ec (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 23#5 u) (BitVec.ofNat 64 (0x1001000 + (0x21ec + 4)))
    (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x21ec (by decide) (by decide)) hU
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hU0 b, hU.pc b, pc4])
    (pubR (R := fun b => (U b).regs) (fun i hi => hU.xi.low.1 i hi) 23#5 _)
    (fun hf => hU.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V5 hV5 r5 m5 _ => ?_
  -- mov x25, x0
  refine vR hz htl 0x21f0 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (V5 b).regs.write 25#5 u) (BitVec.ofNat 64 (0x1001000 + (0x21f0 + 4)))
    (fun b => (V5 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x21f0 (by decide) (by decide)) hV5
    (fun b => by
      have hx : (V5 b).regs.read 0#5 = u := by rw [r5 b, rwn _ _ (by decide), hU0 b]
      rw [exec_movx _ _ _ rfl rfl, hx, hV5.pc b, pc4])
    (pubR (R := fun b => (V5 b).regs) (fun i hi => hV5.xi.low.1 i hi) 25#5 _)
    (fun hf => hV5.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V6 hV6 r6 m6 _ => ?_
  -- cbz x0 (not taken)
  refine vR hz htl 0x21f4 (.cbz .W64 false (.gpr 0#5) 0xf0#64) (fun b => (V6 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x21f4 + 4))) (fun b => (V6 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21f4 (by decide) (by decide)) hV6
    (fun b => by
      have hx : (V6 b).regs.read 0#5 = u := by
        rw [r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), hU0 b]
      rw [exec_cbz64 _ _ _ rfl, hx, if_neg hu0, hV6.pc b, pc4])
    (fun i hi => hV6.xi.low.1 i hi) (fun hf => hV6.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V7 hV7 r7 m7 _ => ?_
  -- the read loop
  have hbl : ∀ a, InRange u ads[abs.length] a → InLive (lsts adl iol ads ios ++
      oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk u ads[abs.length]]) a :=
    fun a ha => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      unfold Q850.Seal.blk InRange at *; simp only at *; rw [hue]; omega⟩
  have hM : ∀ a, (∃ e ∈ uA (vs.getD 1 0) nb aa ads abs, InRange e.1 e.2 a) →
      InLive (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
        [Q850.Seal.blk u ads[abs.length]]) a ∧ ¬ InImage a := fun a h =>
    ⟨inLive_app_l (secU_live hz (lr_of_vr (hV3.r false)) h).1, (secU_live hz (lr_of_vr (hV3.r false)) h).2⟩
  have hx22 : ∀ b, (V7 b).regs.read 22#5 = BitVec.ofNat 64 ads[abs.length] := fun b => by
    rw [r7 b, r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), (hUf b).2.1 22#5 (by decide) (by decide),
      r3 b, rwn _ _ (by decide), r2 b, r1 b, rws]
  refine vat_rd hz hM htl rcA (by decide) hun hbl hV7
    (fun b => by rw [r7 b, r6 b, rws]) hx22 ?_ ?_
  · intro V8 hV8 hD
    have hV8' := vat_pc (vat_smono hV8 secU_snoc) (show BitVec.ofNat 64 (0x1001000 + 0x21f8) +
      0xffffffffffffffc8#64 = 0x10031c0#64 by decide)
    refine h u V8 hV8' hcr2 (fun b => ?_) hu8 hun hue
    obtain ⟨d1, d2, d3, d4⟩ := hD b
    have hr7 := lr_of_vr (hV7.r b)
    have hkr : KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) (fun _ => False)
        (V8 b).mem (V7 b).mem :=
      kx_rd hz hr7 (R := InRange u ads[abs.length])
        (fun a ha => ⟨_, List.mem_singleton_self _, by
          unfold Q850.Seal.blk InRange at *; simp only at *; rw [hue]; omega⟩) d3 _
    refine ⟨fun r h1 h2 h3 h4 h5 => ?_, ?_, fun a ha hd => ?_, ?_, d4⟩
    · rw [d1 r h1 h2 h5 h3, r7 b, r6 b, rwn _ _ h5, r5 b, rwn _ _ h4, (hUf b).2.1 r h1 h2, r3 b,
        rwn _ _ (fun e => by subst e; simp at h1), r2 b, r1 b, rwn _ _ h3]
    · rw [d1 23#5 (by decide) (by decide) (by decide) (by decide), r7 b, r6 b, rwn _ _ (by decide), r5 b, rws]
    · rw [hkr a ha hd, m7 b, m6 b, m5 b, (hUf b).2.2.1 a ha, m3 b, m2 b, m1 b]
    · have hbb := (vblk_bnd hz hr7 (List.mem_append_right _ (List.mem_singleton_self _))).1
      obtain ⟨-, pp2⟩ := Q850.Seal.blk_parts0 hbb
      rw [← (hUf b).2.2.2]
      refine readLe_congr fun q hq => ?_
      have hp1 := pp2 q hq
      rw [d3 _ hp1.2 (fun hs => ((hr7.lx _ (List.mem_append_right _ (List.mem_singleton_self _)) _ hp1.1).2.1)
        ((lfv hz).2.1 _ (scr_belowV hz hs)).1), m7 b, m6 b, m5 b]
  · intro d V' hd hV'
    refine vexit2 hz (M := fun a => (∃ e ∈ uA (vs.getD 1 0) nb aa ads abs, InRange e.1 e.2 a) ∨
      InRange u d a) (fun a ha => ?_) (vat_pc hV' (by decide))
    rcases ha with h | h
    · exact (hM a h).2
    · obtain ⟨e, he, hea⟩ := hbl a (by unfold InRange at *; omega)
      exact ((hV'.r false).lx e he a hea).2.2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS14
/-!
# q850 Task B (vr_sec): one more ad entry (`ah_snoc`)

`AH … (abs ++ [u]) pc` from the facts at the end of an iteration: `VAt` with the new block, the
credits, the kept registers, a memory change confined to `aa`'s cell `i` and the new block, the new
block's prefix and bytes, and the new cell `(u, ads[i])`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem getElem_snoc_lt {α : Type} (l : List α) (a : α) {e : Nat} (h : e < l.length)
    (h' : e < (l ++ [a]).length) : (l ++ [a])[e] = l[e] := List.getElem_append_left h

theorem getElem_snoc_eq {α : Type} (l : List α) (a : α) (h' : l.length < (l ++ [a]).length) :
    (l ++ [a])[l.length] = a := by simp

/-- **One more ad entry**. -/
theorem ah_snoc (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa : BitVec 64} {abs : List (BitVec 64)} {W0 V : Bool → State} {pc0 pc : BitVec 64}
    (hA : AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs pc0 W0 V)
    (hlt : abs.length < ads.length) {u : BitVec 64} {V' : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uA (vs.getD 1 0) nb aa ads abs ++ [(u, ads[abs.length])])) pc
        (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk u ads[abs.length]])
        p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (vs.getD 1 0 + (ads.take abs.length).sum + ads[abs.length]) V')
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
        [Q850.Seal.blk u ads[abs.length]]) ((ads.drop (abs.length + 1)).map oReq ++ vRB kind vs ios ip))
    (hrg : ∀ b, (V' b).regs.read 19#5 = (V b).regs.read 19#5 ∧ (V' b).regs.read 24#5 = (V b).regs.read 24#5 ∧
      (V' b).regs.read 20#5 = (V b).regs.read 20#5 ∧ (V' b).regs.read 27#5 = (V b).regs.read 27#5)
    (hk : ∀ b, KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs))
      (InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16) (V' b).mem (V b).mem)
    (hnew : ∀ b, readLe (V' b).mem (u - 8#64) 8 = max ads[abs.length] 1 ∧
      readBytes (V' b).mem u ads[abs.length] =
        Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take abs.length).sum) ads[abs.length])
    (hcell : ∀ b, (V' b).mem.read64 (aa + BitVec.ofNat 64 (16 * abs.length)) = u ∧
      (V' b).mem.read64 (aa + BitVec.ofNat 64 (16 * abs.length + 8)) = BitVec.ofNat 64 ads[abs.length])
    (hu8 : 8 ≤ u.toNat) (hun : u.toNat + ads[abs.length] ≤ 2 ^ 48) (hue : (u - 8#64).toNat = u.toNat - 8) :
    AH H E C env p s Y kind vs ads ios adl iol ip nb aa (abs ++ [u]) pc W0 V' := by
  have eU := uA_snoc (vs.getD 1 0) nb aa ads abs hlt u
  have eL := la_snoc (lsts adl iol ads ios) (uA (vs.getD 1 0) nb aa ads abs) u ads[abs.length]
  have hK : ∀ b, _ := fun b => ah_keep hz (lr_of_vr (hA.va.r b)) hlt (hk b) (hA.kx b) (hA.pa b) (hA.ae b)
  refine ⟨by simp; omega, ?_, ?_, fun b => (hrg b).1.trans (hA.x19 b), fun b => (hrg b).2.1.trans (hA.x24 b),
    fun b => (hrg b).2.2.1.trans (hA.x20 b), fun b => (hrg b).2.2.2.trans (hA.x27 b), fun b => (hK b).1,
    ?_, fun b e h h' => ?_, fun b e h h' => ?_⟩
  · rw [eU, eL, List.length_append, List.length_singleton, take_succ_sum _ _ hlt, ← Nat.add_assoc]
    exact hW
  · rw [eU, eL, List.length_append, List.length_singleton]; exact hcr
  · rw [eU]
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hA.ub e he
    · rw [List.mem_singleton] at he; subst he; exact ⟨hu8, hun, hue⟩
  · rcases Nat.lt_or_ge e abs.length with hl | hl
    · rw [getElem_snoc_lt _ _ hl]; exact (hK b).2.1 e hl h'
    · have he : e = abs.length := by simp at h; omega
      subst he
      rw [getElem_snoc_eq]; exact hnew b
  · rcases Nat.lt_or_ge e abs.length with hl | hl
    · rw [getElem_snoc_lt _ _ hl]; exact (hK b).2.2 e hl h'
    · have he : e = abs.length := by simp at h; omega
      subst he
      rw [getElem_snoc_eq]; exact hcell b

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS15
/-!
# q850 Task B (vr_sec): the tail of an ad-loop iteration (`va_tail`)

From `0x10031c0` (entry `i` read into `u`): `add x8, x27, x26, lsl #4; str x23, [x8]`,
`ldr x9, [x21, x26, lsl #3]; add x26, x26, #1; cmp x26, x20; str x9, [x8, #8]; b.eq 0x1003224`:
`AH … (abs ++ [u])` at the loop head `0x10031dc` (more entries) or at `0x1003224` (done).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem exec_bcond' (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  show (if _ then _ else _) = _
  split <;> rfl

theorem ofNat_succ12 (i : Nat) :
    BitVec.ofNat 64 i + (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, Nat.add_mod]

theorem shl4 (n : Nat) (h : n < 2 ^ 59) : shift64 (BitVec.ofNat 64 n) .LSL 4 = BitVec.ofNat 64 (16 * n) := by
  show BitVec.ofNat 64 n <<< 4 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  omega

theorem ofNat_eq_iff {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 c) ↔ a = c := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
  · intro e; rw [e]

/-- **The tail of an ad-loop iteration**. -/
theorem va_tail (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa : BitVec 64} {abs : List (BitVec 64)} {W0 V : Bool → State}
    (hA : AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x10031dc#64 W0 V)
    (hlt : abs.length < ads.length)
    (h21 : ∀ b, (V b).regs.read 21#5 = adl) (h26 : ∀ b, (V b).regs.read 26#5 = BitVec.ofNat 64 abs.length)
    (harr : ∀ b, LArr (W0 b).mem adl ads) {u : BitVec 64} {V8 : Bool → State}
    (hV8 : VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uA (vs.getD 1 0) nb aa ads abs ++ [(u, ads[abs.length])])) 0x10031c0#64
        (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk u ads[abs.length]])
        p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
          [Q850.Seal.blk u ads[abs.length]]))
        (vs.getD 1 0 + (ads.take abs.length).sum + ads[abs.length]) V8)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
        [Q850.Seal.blk u ads[abs.length]]) ((ads.drop (abs.length + 1)).map oReq ++ vRB kind vs ios ip))
    (hD : ∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 22#5 → r ≠ 23#5 → r ≠ 25#5 →
          (V8 b).regs.read r = (V b).regs.read r) ∧
        (V8 b).regs.read 23#5 = u ∧
        KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) (fun _ => False)
          (V8 b).mem (V b).mem ∧
        readLe (V8 b).mem (u - 8#64) 8 = max ads[abs.length] 1 ∧
        readBytes (V8 b).mem u ads[abs.length] =
          Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take abs.length).sum) ads[abs.length])
    (hu8 : 8 ≤ u.toNat) (hun : u.toNat + ads[abs.length] ≤ 2 ^ 48) (hue : (u - 8#64).toNat = u.toNat - 8)
    (hnext : ∀ V', AH H E C env p s Y kind vs ads ios adl iol ip nb aa (abs ++ [u]) 0x10031dc#64 W0 V' →
      (∀ b, (V' b).regs.read 21#5 = adl ∧ (V' b).regs.read 26#5 = BitVec.ofNat 64 (abs.length + 1)) →
      abs.length + 1 < ads.length →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s))
    (hdone : ∀ V', AH H E C env p s Y kind vs ads ios adl iol ip nb aa (abs ++ [u]) 0x1003224#64 W0 V' →
      abs.length + 1 = ads.length →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V8 (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 : 8 * ads.length ≤ 2 ^ 48 := by
    have hn : ads.length ≠ 0 := by omega
    have he : (adl, 8 * lcap ads.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
    have hb := (vblk_bnd hz (lr_of_vr (hA.va.r false)) (List.mem_append_left _ he)).1
    simp only at hb
    have := lcap_le (Nat.pos_of_ne_zero hn); omega
  have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hbA : 8 ≤ aa.toNat ∧ aa.toNat + 16 * ads.length ≤ 2 ^ 48 := ⟨(hA.ub _ hmA).1, (hA.ub _ hmA).2.1⟩
  have hcl : ∀ q r, q + r < 16 * ads.length →
      InLive (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs))
        (aa + BitVec.ofNat 64 q + BitVec.ofNat 64 r) := fun q r hq =>
    ur_live hz (lr_of_vr (hA.va.r false)) hmA (by
      show InRange aa (16 * ads.length) _; unfold InRange; rw [tn_add2 (by omega)]; omega)
  have hc16 : ∀ a, InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16 a → InRange aa (16 * ads.length) a :=
    fun a ha => by rw [ir_off (by omega)] at ha; unfold InRange; omega
  have hc1 : ∀ a, InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 8 a →
      InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16 a := fun a ha => by unfold InRange at *; omega
  have hc2 : ∀ a, InRange (aa + BitVec.ofNat 64 (16 * abs.length + 8)) 8 a →
      InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16 a := fun a ha => by
    rw [ir_off (by omega)] at ha; rw [ir_off (by omega)]; omega
  have t1 : (aa + BitVec.ofNat 64 (16 * abs.length)).toNat + 8 ≤ 2 ^ 64 := by rw [tn_add (by omega)]; omega
  have t2 : (aa + BitVec.ofNat 64 (16 * abs.length + 8)).toNat + 8 ≤ 2 ^ 64 := by
    rw [tn_add (by omega)]; omega
  have hV8' := vat_pc hV8 (show (0x10031c0#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x21c0) by decide)
  have d1 := fun b => (hD b).1
  have hx27 : ∀ b, (V8 b).regs.read 27#5 = aa := fun b =>
    (d1 b 27#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hA.x27 b)
  have hx26 : ∀ b, (V8 b).regs.read 26#5 = BitVec.ofNat 64 abs.length := fun b =>
    (d1 b 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h26 b)
  -- add x8, x27, x26, lsl #4
  refine vR hz htl 0x21c0 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 27#5) (.gpr 26#5) .LSL 4)
    (fun b => (V8 b).regs.write 8#5 (aa + BitVec.ofNat 64 (16 * abs.length)))
    (BitVec.ofNat 64 (0x1001000 + (0x21c0 + 4))) (fun b => (V8 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21c0 (by decide) (by decide)) hV8'
    (fun b => by rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl, hx27 b, hx26 b, shl4 _ (by omega), hV8'.pc b, pc4])
    (pubR (R := fun b => (V8 b).regs) (fun i hi => hV8'.xi.low.1 i hi) 8#5 _)
    (fun hf => hV8'.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V9 hV9 r9 m9 _ => ?_
  -- str x23, [x8]
  refine vSh hz htl 0x21c4 (.gpr 23#5) (.Offset (.gpr 8#5) 0#64) (aa + BitVec.ofNat 64 (16 * abs.length)) u
    rfl (by decide) (by decide) (Q850.Seal.nl_29 0x21c4 (by decide) (by decide)) hV9
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [if_neg (by decide), r9 b, rws, BitVec.add_zero])
    (fun b => by rw [rd64r _ _ rfl, r9 b, rwn _ _ (by decide), (hD b).2.1])
    (fun q hq => inLive_app_l (hcl _ _ (by omega)))
    fun V10 hV10 r10 m10 p10 => ?_
  -- ldr x9, [x21, x26, lsl #3]
  have hx21 : ∀ b, (V10 b).regs.read 21#5 = adl := fun b => by
    rw [r10 b, r9 b, rwn _ _ (by decide), d1 b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide),
      h21 b]
  have hx26' : ∀ b, (V10 b).regs.read 26#5 = BitVec.ofNat 64 abs.length := fun b => by
    rw [r10 b, r9 b, rwn _ _ (by decide), hx26 b]
  have hrd : ∀ b, (V10 b).mem.read64 (adl + BitVec.ofNat 64 (8 * abs.length)) =
      BitVec.ofNat 64 ads[abs.length] ∧ RwN (V10 b).mem (adl + BitVec.ofNat 64 (8 * abs.length)) 8 := fun b => by
    have hr := lr_of_vr (hV10.r b)
    rw [List.append_assoc] at hr
    refine ah_arr hz hr hlt (fun a ha => ?_) (harr b)
    have hna : ¬ InRange aa (16 * ads.length) a := fun h' =>
      ldisj hz (lr_of_vr (hA.va.r b)) ha (ur_in hz (lr_of_vr (hA.va.r b)) hmA h')
    rw [m10 b, kw64 t1 _ _ (fun h' => hna (hc16 a (hc1 a h'))), m9 b,
      (hD b).2.2.1 a (Or.inl (inLive_app_l ha)) id, (hA.kx b) a (Or.inl (inLive_app_l ha)) hna]
  refine vL hz htl 0x21c8 .W64 .X64 9#5 (.RegOffset (.gpr 21#5) (.gpr 26#5) .UXTX 3)
    (adl + BitVec.ofNat 64 (8 * abs.length)) (BitVec.ofNat 64 ads[abs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x21c8 (by decide) (by decide)) rfl (by decide) hV10
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, extendVal]
      rw [if_neg (by decide), if_neg (by decide), hx21 b, hx26' b, shl3 _ (by omega)])
    (fun b => canRead_rw (hrd b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hrd b).1)
    fun V11 hV11 r11 m11 => ?_
  -- add x26, x26, #1
  refine vR hz htl 0x21cc (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 1#12 false)
    (fun b => (V11 b).regs.write 26#5 (BitVec.ofNat 64 (abs.length + 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x21cc + 4))) (fun b => (V11 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21cc (by decide) (by decide)) hV11
    (fun b => by
      have hx : (V11 b).regs.read 26#5 = BitVec.ofNat 64 abs.length := by
        rw [r11 b, rwn _ _ (by decide), hx26' b]
      rw [exec_addi _ _ _ _ rfl rfl, hx, ofNat_succ12, hV11.pc b, pc4])
    (pubR (R := fun b => (V11 b).regs) (fun i hi => hV11.xi.low.1 i hi) 26#5 _)
    (fun hf => hV11.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V12 hV12 r12 m12 p12 => ?_
  -- cmp x26, x20
  have hx20 : ∀ b, (V12 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := fun b => by
    rw [r12 b, rwn _ _ (by decide), r11 b, rwn _ _ (by decide), r10 b, r9 b, rwn _ _ (by decide),
      d1 b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hA.x20 b]
  refine vR hz htl 0x21d0 (.addSubShift .W64 .SUBS .xzr (.gpr 26#5) (.gpr 20#5) .LSL 0) (fun b => (V12 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x21d0 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (abs.length + 1)) (BitVec.ofNat 64 ads.length)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21d0 (by decide) (by decide)) hV12
    (fun b => by
      have hx : (V12 b).regs.read 26#5 = BitVec.ofNat 64 (abs.length + 1) := by rw [r12 b, rws]
      rw [exec_cmpx _ _ _ rfl rfl, hx, hx20 b, hV12.pc b, pc4])
    (fun i hi => hV12.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V13 hV13 r13 m13 p13 => ?_
  -- str x9, [x8, #8]
  refine vSh hz htl 0x21d4 (.gpr 9#5) (.Offset (.gpr 8#5) 8#64) (aa + BitVec.ofNat 64 (16 * abs.length + 8))
    (BitVec.ofNat 64 ads[abs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x21d4 (by decide) (by decide)) hV13
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [if_neg (by decide), r13 b, r12 b, rwn _ _ (by decide), r11 b, rwn _ _ (by decide), r10 b, r9 b, rws,
        BitVec.add_assoc, ← BitVec.ofNat_add])
    (fun b => by rw [rd64r _ _ rfl, r13 b, r12 b, rwn _ _ (by decide), r11 b, rws])
    (fun q hq => inLive_app_l (hcl _ _ (by omega)))
    fun V14 hV14 r14 m14 p14 => ?_
  -- b.eq 0x1003224
  have hcnd : ConditionHolds .EQ (cmp64 (BitVec.ofNat 64 (abs.length + 1)) (BitVec.ofNat 64 ads.length)) =
      decide (abs.length + 1 = ads.length) := by
    rw [show ConditionHolds .EQ (cmp64 (BitVec.ofNat 64 (abs.length + 1)) (BitVec.ofNat 64 ads.length)) =
      (cmp64 (BitVec.ofNat 64 (abs.length + 1)) (BitVec.ofNat 64 ads.length)).z from rfl, cmp64_z]
    exact decide_eq_decide.2 (ofNat_eq_iff (by omega) (by omega))
  refine vR hz htl 0x21d8 (.bCond .EQ 0x4c#64) (fun b => (V14 b).regs)
    (if abs.length + 1 = ads.length then 0x1003224#64 else 0x10031dc#64) (fun b => (V14 b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21d8 (by decide) (by decide)) hV14
    (fun b => by
      rw [exec_bcond', p14 b, p13 b, hcnd, hV14.pc b]
      by_cases hn : abs.length + 1 = ads.length
      · simp only [hn, decide_true, if_true]; rfl
      · simp only [hn, decide_false, Bool.false_eq_true, if_false]; rfl)
    (fun i hi => hV14.xi.low.1 i hi) (fun hf => hV14.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V15 hV15 r15 m15 p15 => ?_
  -- the facts for `AH (abs ++ [u])`
  have hreg : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 22#5 → r ≠ 23#5 → r ≠ 25#5 → r ≠ 26#5 →
      (V15 b).regs.read r = (V b).regs.read r := fun b r h1 h2 h3 h4 h5 h6 => by
    rw [r15 b, r14 b, r13 b, r12 b, rwn _ _ h6, r11 b, rwn _ _ (fun e => by subst e; simp at h1), r10 b, r9 b,
      rwn _ _ (fun e => by subst e; simp at h1), d1 b r h1 h2 h3 h4 h5]
  have hk : ∀ b, KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs))
      (InRange (aa + BitVec.ofNat 64 (16 * abs.length)) 16) (V15 b).mem (V b).mem := fun b a ha hd => by
    rw [m15 b, m14 b, kw64 t2 _ _ (fun h => hd (hc2 a h)), m13 b, m12 b, m11 b, m10 b,
      kw64 t1 _ _ (fun h => hd (hc1 a h)), m9 b, (hD b).2.2.1 a ha id]
  have hbk : ∀ b a, InRange (Q850.Seal.blk u ads[abs.length]).1 (Q850.Seal.blk u ads[abs.length]).2 a →
      (V15 b).mem.read8 a = (V8 b).mem.read8 a := fun b a ha => by
    have hna : ¬ InRange aa (16 * ads.length) a := fun h' =>
      ldisj hz (lr_of_vr (hV8.r b)) (inLive_app_r (ur_in hz (lr_of_vr (hA.va.r b)) hmA h'))
        ⟨_, List.mem_singleton_self _, ha⟩
    rw [m15 b, m14 b, kw64 t2 _ _ (fun h => hna (hc16 a (hc2 a h))), m13 b, m12 b, m11 b, m10 b,
      kw64 t1 _ _ (fun h => hna (hc16 a (hc1 a h))), m9 b]
  have hnew : ∀ b, readLe (V15 b).mem (u - 8#64) 8 = max ads[abs.length] 1 ∧
      readBytes (V15 b).mem u ads[abs.length] =
        Q850.Seal.seg p (s b) (vs.getD 1 0 + (ads.take abs.length).sum) ads[abs.length] := fun b => by
    have hbb := (vblk_bnd hz (lr_of_vr (hV8.r b)) (List.mem_append_right _ (List.mem_singleton_self _))).1
    have hc := bf_congr hbb (hbk b)
    rw [hc.1, hc.2]; exact ⟨(hD b).2.2.2.1, (hD b).2.2.2.2⟩
  have hap : Apart (aa + BitVec.ofNat 64 (16 * abs.length)) 8 (aa + BitVec.ofNat 64 (16 * abs.length + 8)) 8 :=
    fun q hq => off_nir t2 (by rw [ir_off (by omega), tn_add2 (by omega)]; omega)
  have hcell : ∀ b, (V15 b).mem.read64 (aa + BitVec.ofNat 64 (16 * abs.length)) = u ∧
      (V15 b).mem.read64 (aa + BitVec.ofNat 64 (16 * abs.length + 8)) = BitVec.ofNat 64 ads[abs.length] :=
    fun b => by
      rw [m15 b, m14 b, read64_write64_apart _ _ _ _ hap, read64_write64_same, m13 b, m12 b, m11 b, m10 b,
        read64_write64_same]
      exact ⟨rfl, rfl⟩
  have hrg : ∀ b, (V15 b).regs.read 19#5 = (V b).regs.read 19#5 ∧ (V15 b).regs.read 24#5 = (V b).regs.read 24#5 ∧
      (V15 b).regs.read 20#5 = (V b).regs.read 20#5 ∧ (V15 b).regs.read 27#5 = (V b).regs.read 27#5 := fun b =>
    ⟨hreg b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg b 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  by_cases hn : abs.length + 1 = ads.length
  · rw [if_pos hn] at hV15
    exact hdone V15 (ah_snoc hz hA hlt hV15 hcr hrg hk hnew hcell hu8 hun hue) hn
  · rw [if_neg hn] at hV15
    refine hnext V15 (ah_snoc hz hA hlt hV15 hcr hrg hk hnew hcell hu8 hun hue) (fun b => ⟨?_, ?_⟩) (by omega)
    · rw [hreg b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h21 b]
    · rw [r15 b, r14 b, r13 b, r12 b, rws]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS16
/-!
# q850 Task B (vr_sec): helpers for the ad phase's setup

* `ah_nil`: `AH … []` from the pair right after `aa`'s allocation (registers only changed since).
* `mcAA` (the `aa` malloc at `0x21a4`), `exec_movxz` (`mov xd, xzr`), `shl4b`, `vfrw` (frame cells are
  read-write), `nads_bnd` (`8 * |ads| ≤ 2^48`), `vk_rd64` (a frame word kept by `VK`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcAA : Q850.Seal.MalCode 0x21a4 0x2f7c#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem exec_movxz (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem shl4b (n : Nat) (h : n < 2 ^ 59) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := shl4 n h

theorem vfrw (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {pc : BitVec 64} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c T) (b : Bool) (cc : Nat) (hcc : cc + 8 ≤ 0xf0) :
    RwN (T b).mem (vq p + BitVec.ofNat 64 cc) 8 := fun i hi =>
  (lr_rw hz (lr_of_vr (hW.r b)) (scr_vq (vq_facts hz).1 cc i (by omega))).1

theorem nads_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) :
    8 * ads.length ≤ 2 ^ 48 := by
  by_cases hn : ads.length = 0
  · omega
  have he : (adl, 8 * lcap ads.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have := lcap_le (Nat.pos_of_ne_zero hn); omega

theorem nios_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) :
    8 * ios.length ≤ 2 ^ 48 := by
  by_cases hn : ios.length = 0
  · omega
  have he : (iol, 8 * lcap ios.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have := lcap_le (Nat.pos_of_ne_zero hn); omega

/-- A frame word in `VK`'s cells, kept. -/
theorem vk_rd64 {L0 : Live} {m m' : Memory} (hk : ∀ a, VK p L0 a → m'.read8 a = m.read8 a) (cc : Nat)
    (hcc : (0x18 ≤ cc ∧ cc + 8 ≤ 0x20) ∨ (0x28 ≤ cc ∧ cc + 8 ≤ 0x30) ∨ (0x60 ≤ cc ∧ cc + 8 ≤ 0x80)) :
    m'.read64 (vq p + BitVec.ofNat 64 cc) = m.read64 (vq p + BitVec.ofNat 64 cc) :=
  read64_congr (P := VK p L0) hk _ fun i hi =>
    Or.inr ⟨cc + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

/-- **`AH … []`** right after `aa`'s allocation. -/
theorem ah_nil {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa pc : BitVec 64}
    {U V : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) (InRange nb (vs.getD 1 0))) pc
      (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)] ++ [Q850.Seal.blk aa (16 * ads.length)]) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)] ++
        [Q850.Seal.blk aa (16 * ads.length)]))
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)] ++
        [Q850.Seal.blk aa (16 * ads.length)]))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)] ++
        [Q850.Seal.blk aa (16 * ads.length)]))
      (vs.getD 1 0) V)
    (hcr : CR p (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)] ++ [Q850.Seal.blk aa (16 * ads.length)])
      (ads.map oReq ++ vRB kind vs ios ip))
    (hrg : ∀ b, (V b).regs.read 19#5 = (U b).regs.read 19#5 ∧ (V b).regs.read 24#5 = (U b).regs.read 24#5)
    (h20 : ∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) (h27 : ∀ b, (V b).regs.read 27#5 = aa)
    (hm : ∀ b, (V b).mem = (U b).mem)
    (hb : 8 ≤ nb.toNat ∧ nb.toNat + vs.getD 1 0 ≤ 2 ^ 48 ∧ (nb - 8#64).toNat = nb.toNat - 8)
    (ha : 8 ≤ aa.toNat ∧ aa.toNat + 16 * ads.length ≤ 2 ^ 48 ∧ (aa - 8#64).toNat = aa.toNat - 8) :
    AH H E C env p s Y kind vs ads ios adl iol ip nb aa [] pc U V := by
  have eL : lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads []) =
      lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)] ++ [Q850.Seal.blk aa (16 * ads.length)] := by
    simp [uA, oBlks]
  refine ⟨by simp, ?_, ?_, fun b => (hrg b).1, fun b => (hrg b).2, h20, h27,
    fun b a _ _ => by rw [hm b], ?_, fun b e h => absurd h (by simp), fun b e h => absurd h (by simp)⟩
  · rw [eL]
    simp only [List.length_nil, List.take_zero, List.sum_nil, Nat.add_zero]
    exact vat_smono hV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha =>
      ha.elim Or.inl fun h => Or.inr ⟨(nb, vs.getD 1 0), by simp [uA], h⟩⟩
  · rw [eL]; simpa using hcr
  · intro e he
    simp only [uA, List.zip_nil_left, List.append_nil, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hb
    · exact ha

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS17
/-!
# q850 Task B (vr_sec): the ad phase's setup (`va_setup`)

From the nonce's end `0x1003194`: `ldur x20, [x29, #-32]` (`|ads|`), `lsl x8, x20, #4`, `max (16 |ads|) 1`,
`OPENSSL_malloc` (`aa`), `cbz x0` (not taken), `mov x27, x0`, `cbz x20` → `AH … []` at `0x1003224`
(no ads); otherwise `ldur x21, [x29, #-24]` (`adl`), `mov x26, xzr`, `b` → `AH … []` at the loop head.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The ad phase's setup**. -/
theorem va_setup (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W : Bool → State}
    (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    {nb : BitVec 64} {V : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) (InRange nb (vs.getD 1 0)))
        0x1003194#64 (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]))
        (vs.getD 1 0) V)
    (hcr : CR p (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) (vRA kind vs ads ios ip))
    (hf : ∀ b, (V b).regs.read 19#5 = 0x1011000#64 ∧
        (V b).regs.read 24#5 = (if kind = 2 then BitVec.ofNat 64 (vs.getD 2 0) else 0#64) ∧
        (V b).mem.read64 (vq p + BitVec.ofNat 64 0x38) = nb ∧
        (V b).mem.read64 (vq p + BitVec.ofNat 64 0x20) = BitVec.ofNat 64 (vs.getD 1 0) ∧
        readLe (V b).mem (nb - 8#64) 8 = max (vs.getD 1 0) 1 ∧
        readBytes (V b).mem nb (vs.getD 1 0) = Q850.Seal.seg p (s b) 0 (vs.getD 1 0) ∧
        (∀ a, VK p (lsts adl iol ads ios) a → (V b).mem.read8 a = (W b).mem.read8 a))
    (hb8 : 8 ≤ nb.toNat) (hbn : nb.toNat + vs.getD 1 0 ≤ 2 ^ 48) (hbe : (nb - 8#64).toNat = nb.toNat - 8)
    (h : ∀ (aa : BitVec 64) (U V' : Bool → State) (pc : BitVec 64),
      AH H E C env p s Y kind vs ads ios adl iol ip nb aa [] pc U V' →
      UF p s kind vs ads (lsts adl iol ads ios) nb aa W U →
      (ads = [] ∧ pc = 0x1003224#64 ∨ ads ≠ [] ∧ pc = 0x10031dc#64 ∧
        ∀ b, (V' b).regs.read 21#5 = adl ∧ (V' b).regs.read 26#5 = BitVec.ofNat 64 0) →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := nads_bnd hz (lr_of_vr (hV.r false))
  have hV0 := vat_pc hV (show (0x1003194#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2194) by decide)
  have hk0 : ∀ b, (V b).mem.read64 (vq p + BitVec.ofNat 64 0x70) = BitVec.ofNat 64 ads.length := fun b => by
    rw [vk_rd64 (hf b).2.2.2.2.2.2 0x70 (by omega)]; exact hW.vl.m70 b
  -- ldur x20, [x29, #-32]
  refine vL hz htl 0x2194 .W64 .X64 20#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe0#64)
    (vq p + BitVec.ofNat 64 0x70) (BitVec.ofNat 64 ads.length) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2194 (by decide) (by decide)) rfl (by decide) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV0.x29 b) b 0x70 _ (by decide))
    (fun b => canRead_rw (vfrw hz hV0 b 0x70 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hk0 b)
    fun V1 hV1 r1 m1 => ?_
  -- lsl x8, x20, #4
  refine vR hz htl 0x2198 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 20#5) 60 59)
    (fun b => (V1 b).regs.write 8#5 (BitVec.ofNat 64 (16 * ads.length)))
    (BitVec.ofNat 64 (0x1001000 + (0x2198 + 4))) (fun b => (V1 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2198 (by decide) (by decide)) hV1
    (fun b => by
      have hx : (V1 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := by rw [r1 b, rws]
      rw [exec_lsl4 _ _ _ rfl rfl, hx, shl4b _ (by omega), hV1.pc b, pc4])
    (pubR (R := fun b => (V1 b).regs) (fun i hi => hV1.xi.low.1 i hi) 8#5 _)
    (fun hf => hV1.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 _ => ?_
  -- cmp x8, #1
  refine vR hz htl 0x219c (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false) (fun b => (V2 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x219c + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (16 * ads.length)) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x219c (by decide) (by decide)) hV2
    (fun b => by
      have hx : (V2 b).regs.read 8#5 = BitVec.ofNat 64 (16 * ads.length) := by rw [r2 b, rws]
      rw [exec_cmpi _ _ _ rfl, hx, hV2.pc b, pc4])
    (fun i hi => hV2.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V3 hV3 r3 m3 p3 => ?_
  -- csinc x0, x8, xzr, hi
  refine vR hz htl 0x21a0 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI)
    (fun b => (V3 b).regs.write 0#5 (BitVec.ofNat 64 (max (16 * ads.length) 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x21a0 + 4))) (fun b => (V3 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21a0 (by decide) (by decide)) hV3
    (fun b => by
      have hx : (V3 b).regs.read 8#5 = BitVec.ofNat 64 (16 * ads.length) := by rw [r3 b, r2 b, rws]
      rw [exec_csincz _ _ _ _ rfl rfl, p3 b, hx, Q850.Seal.csinc_max _ (by omega), hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun i hi => hV3.xi.low.1 i hi) 0#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  -- bl OPENSSL_malloc
  rw [vRA_eq] at hcr
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr 0#64
  have hbl : ∀ a, InRange nb (vs.getD 1 0) a →
      InLive (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) a := fun a ha =>
    ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      unfold Q850.Seal.blk InRange at *; simp only at *; rw [hbe]; omega⟩
  have hM : ∀ a, InRange nb (vs.getD 1 0) a →
      InLive (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) a ∧ ¬ InImage a := fun a ha =>
    ⟨hbl a ha, let ⟨e, he, hea⟩ := hbl a ha; ((hV4.r false).lx e he a hea).2.2⟩
  refine vat_mal hz (M := InRange nb (vs.getD 1 0)) hM htl mcAA hV4 (fun b => by rw [r4 b, rws]) (by omega)
    ⟨cP, cC, cB, cR⟩ fun aa U hU hUf ha8 han hae => ?_
  have hcr2 := (cr_pop hcr aa).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) aa (16 * ads.length)
    p.b p.n p.t
  rw [e1, e2, e3] at hU
  have ha0 : aa ≠ 0#64 := fun e => by rw [e] at ha8; simp at ha8
  have hU0 : ∀ b, (U b).regs.read 0#5 = aa := fun b => (hUf b).1
  -- the facts about `U`
  have hUV : ∀ b a, InLive (lsts adl iol ads ios ++ [Q850.Seal.blk nb (vs.getD 1 0)]) a ∨ VFr p a →
      (U b).mem.read8 a = (V b).mem.read8 a := fun b a ha =>
    ((hUf b).2.2.1 a ha).trans (by rw [m4 b, m3 b, m2 b, m1 b])
  have hUr : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 8#5 → r ≠ 20#5 →
      (U b).regs.read r = (V b).regs.read r := fun b r h1 h2 h3 h4 => by
    rw [(hUf b).2.1 r h1 h2, r4 b, rwn _ _ (fun e => by subst e; simp at h1), r3 b, r2 b, rwn _ _ h3, r1 b,
      rwn _ _ h4]
  have hfr : ∀ b cc, cc + 8 ≤ 0xf0 → (U b).mem.read64 (vq p + BitVec.ofNat 64 cc) =
      (V b).mem.read64 (vq p + BitVec.ofNat 64 cc) := fun b cc hcc =>
    read64_congr (P := VFr p) (fun a ha => hUV b a (Or.inr ha)) _ fun i hi =>
      ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hUF : UF p s kind vs ads (lsts adl iol ads ios) nb aa W U := fun b => by
    have hbb := (vblk_bnd hz (lr_of_vr (hV4.r b)) (List.mem_append_right _ (List.mem_singleton_self _))).1
    have hc := bf_congr hbb fun a ha => hUV b a (Or.inl ⟨_, List.mem_append_right _
      (List.mem_singleton_self _), ha⟩)
    refine ⟨(hUr b 19#5 (by decide) (by decide) (by decide) (by decide)).trans (hf b).1,
      (hUr b 24#5 (by decide) (by decide) (by decide) (by decide)).trans (hf b).2.1,
      (hfr b 0x38 (by decide)).trans (hf b).2.2.1, (hfr b 0x20 (by decide)).trans (hf b).2.2.2.1,
      hc.1.trans (hf b).2.2.2.2.1, hc.2.trans (hf b).2.2.2.2.2.1, (hUf b).2.2.2, fun a ha => ?_⟩
    exact (hUV b a (match vk_frame ha with
      | Or.inl h => Or.inl (inLive_app_l h)
      | Or.inr h => Or.inr h)).trans ((hf b).2.2.2.2.2.2 a ha)
  -- cbz x0 (not taken)
  refine vR hz htl 0x21a8 (.cbz .W64 false (.gpr 0#5) 0x13c#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x21a8 + 4))) (fun b => (U b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21a8 (by decide) (by decide)) hU
    (fun b => by rw [exec_cbz64 _ _ _ rfl, hU0 b, if_neg ha0, hU.pc b, pc4])
    (fun i hi => hU.xi.low.1 i hi) (fun hf => hU.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V5 hV5 r5 m5 _ => ?_
  -- mov x27, x0
  refine vR hz htl 0x21ac (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (V5 b).regs.write 27#5 aa) (BitVec.ofNat 64 (0x1001000 + (0x21ac + 4)))
    (fun b => (V5 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x21ac (by decide) (by decide)) hV5
    (fun b => by
      have hx : (V5 b).regs.read 0#5 = aa := by rw [r5 b, hU0 b]
      rw [exec_movx _ _ _ rfl rfl, hx, hV5.pc b, pc4])
    (pubR (R := fun b => (V5 b).regs) (fun i hi => hV5.xi.low.1 i hi) 27#5 _)
    (fun hf => hV5.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V6 hV6 r6 m6 _ => ?_
  -- cbz x20, 0x1003224
  have hx20 : ∀ b, (V6 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := fun b => by
    rw [r6 b, rwn _ _ (by decide), r5 b, (hUf b).2.1 20#5 (by decide) (by decide), r4 b, rwn _ _ (by decide),
      r3 b, r2 b, rwn _ _ (by decide), r1 b, rws]
  have ep1 : BitVec.ofNat 64 (0x1001000 + (0x21ac + 4)) + 0x74#64 = 0x1003224#64 := by decide
  have ep2 : BitVec.ofNat 64 (0x1001000 + (0x21ac + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + (0x21b0 + 4)) := by
    decide
  refine vR hz htl 0x21b0 (.cbz .W64 false (.gpr 20#5) 0x74#64) (fun b => (V6 b).regs)
    (if ads.length = 0 then 0x1003224#64 else BitVec.ofNat 64 (0x1001000 + (0x21b0 + 4)))
    (fun b => (V6 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21b0 (by decide) (by decide)) hV6
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, hx20 b, hV6.pc b]
      by_cases hn : ads.length = 0
      · rw [if_pos (by rw [hn]), if_pos hn, ep1]
      · rw [if_neg (fun e => hn ((ofNat_eq_iff (by omega) (by omega)).1 e)), if_neg hn, ep2])
    (fun i hi => hV6.xi.low.1 i hi) (fun hf => hV6.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V7 hV7 r7 m7 _ => ?_
  have hrg7 : ∀ b, (V7 b).regs.read 19#5 = (U b).regs.read 19#5 ∧ (V7 b).regs.read 24#5 = (U b).regs.read 24#5 :=
    fun b => ⟨by rw [r7 b, r6 b, rwn _ _ (by decide), r5 b], by rw [r7 b, r6 b, rwn _ _ (by decide), r5 b]⟩
  have hm7 : ∀ b, (V7 b).mem = (U b).mem := fun b => by rw [m7 b, m6 b, m5 b]
  by_cases hn : ads.length = 0
  · rw [if_pos hn] at hV7
    exact h aa U V7 _ (ah_nil hV7 hcr2 hrg7 (fun b => by rw [r7 b, hx20 b])
      (fun b => by rw [r7 b, r6 b, rws]) hm7 ⟨hb8, hbn, hbe⟩ ⟨ha8, han, hae⟩) hUF
      (Or.inl ⟨List.length_eq_zero_iff.1 hn, rfl⟩)
  · rw [if_neg hn] at hV7
    -- ldur x21, [x29, #-24]
    have hk1 : ∀ b, (V7 b).mem.read64 (vq p + BitVec.ofNat 64 0x78) = adl := fun b => by
      rw [hm7 b, hfr b 0x78 (by decide), vk_rd64 (hf b).2.2.2.2.2.2 0x78 (by omega)]; exact hW.vl.m78 b
    refine vL hz htl 0x21b4 .W64 .X64 21#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64)
      (vq p + BitVec.ofNat 64 0x78) adl rfl (by decide) (by decide)
      (Q850.Seal.nl_29 0x21b4 (by decide) (by decide)) rfl (by decide) hV7
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => vfpea (fun b => hV7.x29 b) b 0x78 _ (by decide))
      (fun b => canRead_rw (vfrw hz hV7 b 0x78 (by decide)))
      (fun b => by simp only [ldVal, Mem.readSized]; exact hk1 b)
      fun V8 hV8 r8 m8 => ?_
    -- mov x26, xzr
    refine vR hz htl 0x21b8 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr .xzr .LSL 0)
      (fun b => (V8 b).regs.write 26#5 0#64) (BitVec.ofNat 64 (0x1001000 + (0x21b8 + 4)))
      (fun b => (V8 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x21b8 (by decide) (by decide)) hV8
      (fun b => by rw [exec_movxz _ _ rfl, hV8.pc b, pc4])
      (pubR (R := fun b => (V8 b).regs) (fun i hi => hV8.xi.low.1 i hi) 26#5 _)
      (fun hf => hV8.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
      fun V9 hV9 r9 m9 _ => ?_
    -- b 0x10031dc
    refine vR hz htl 0x21bc (.b 0x20#64) (fun b => (V9 b).regs) 0x10031dc#64 (fun b => (V9 b).pstate) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x21bc (by decide) (by decide)) hV9
      (fun b => by
        rw [Q786.exec_b, hV9.pc b, show BitVec.ofNat 64 (0x1001000 + (0x21b8 + 4)) + 0x20#64 = 0x10031dc#64 by decide])
      (fun i hi => hV9.xi.low.1 i hi) (fun hf => hV9.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V10 hV10 r10 m10 _ => ?_
    refine h aa U V10 _ (ah_nil hV10 hcr2 (fun b => ?_) (fun b => ?_) (fun b => ?_)
      (fun b => by rw [m10 b, m9 b, m8 b, hm7 b]) ⟨hb8, hbn, hbe⟩ ⟨ha8, han, hae⟩) hUF
      (Or.inr ⟨fun e => hn (by rw [e]; rfl), rfl, fun b => ⟨?_, ?_⟩⟩)
    · rw [r10 b, r9 b, rwn _ _ (by decide), r8 b, rwn _ _ (by decide), rwn _ _ (by decide)]; exact hrg7 b
    · rw [r10 b, r9 b, rwn _ _ (by decide), r8 b, rwn _ _ (by decide), r7 b, hx20 b]
    · rw [r10 b, r9 b, rwn _ _ (by decide), r8 b, rwn _ _ (by decide), r7 b, r6 b, rws]
    · rw [r10 b, r9 b, rwn _ _ (by decide), r8 b, rws]
    · rw [r10 b, r9 b, rws]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS18
/-!
# q850 Task B (vr_sec): the ad loop (`va_loop`) and the nonce + ad phases (`vs_ads`)

* `va_loop`: from `AH … abs` at the loop head (`|abs| < |ads|`, `x21 = adl`, `x26 = |abs|`), by
  induction on `|ads| - |abs|`, to `AH … abs'` at `0x1003224` with `|abs'| = |ads|`.
* `vs_ads`: from `VT` at `0x1003150` to `AH … abs` at `0x1003224` (`|abs| = |ads|`) with `UF` for the pair
  after `aa`'s allocation.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The ad loop**. -/
theorem va_loop (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) {nb aa : BitVec 64} {W W0 : Bool → State}
    (harr : ∀ b, LArr (W b).mem adl ads)
    (hW0 : ∀ b a, InLive (lsts adl iol ads ios) a → (W0 b).mem.read8 a = (W b).mem.read8 a)
    (hdone : ∀ abs V', AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x1003224#64 W0 V' →
      abs.length = ads.length → TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    ∀ (m : Nat) (abs : List (BitVec 64)) (V : Bool → State), ads.length - abs.length = m →
      abs.length < ads.length →
      AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x10031dc#64 W0 V →
      (∀ b, (V b).regs.read 21#5 = adl ∧ (V b).regs.read 26#5 = BitVec.ofNat 64 abs.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  intro m
  induction m with
  | zero => intro abs V hm hlt; omega
  | succ m ih =>
    intro abs V hm hlt hA hr
    have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
    have hkl : ∀ b a, InLive (lsts adl iol ads ios) a → (V b).mem.read8 a = (W0 b).mem.read8 a := fun b a ha =>
      hA.kx b a (Or.inl (inLive_app_l ha)) fun h' =>
        ldisj hz (lr_of_vr (hA.va.r b)) ha (ur_in hz (lr_of_vr (hA.va.r b)) hmA h')
    have harr0 : ∀ b, LArr (W0 b).mem adl ads := fun b i hi =>
      (ah_arr hz (lr_of_vr (hA.va.r b)) hi (hW0 b) (harr b)).1
    have hrd : ∀ b, (V b).mem.read64 (adl + BitVec.ofNat 64 (8 * abs.length)) = BitVec.ofNat 64 ads[abs.length] ∧
        RwN (V b).mem (adl + BitVec.ofNat 64 (8 * abs.length)) 8 := fun b =>
      ah_arr hz (lr_of_vr (hA.va.r b)) hlt (hkl b) (harr0 b)
    refine va_head hz hp hA hlt (fun b => (hr b).1) (fun b => (hr b).2) hrd
      fun u V8 hV8 hcr hD hu8 hun hue => ?_
    refine va_tail hz hA hlt (fun b => (hr b).1) (fun b => (hr b).2) harr0 hV8 hcr hD hu8 hun hue
      (fun V' hA' hr' hlt' => ?_) (fun V' hA' hn => hdone _ V' hA' (by simp; omega))
    exact ih (abs ++ [u]) V' (by simp; omega) (by simp; omega) hA' (fun b => ⟨(hr' b).1, by simp [(hr' b).2]⟩)

/-- **The nonce and the ads**, from `VT`. -/
theorem vs_ads (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W : Bool → State}
    (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ (nb aa : BitVec 64) (abs : List (BitVec 64)) (U V : Bool → State),
      AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x1003224#64 U V → abs.length = ads.length →
      UF p s kind vs ads (lsts adl iol ads ios) nb aa W U →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  vs_nonce hz hW hp fun nb V hV hcr hf hb8 hbn hbe =>
    va_setup hz hW hV hcr hf hb8 hbn hbe fun aa U V' pc hA hUF hc => by
      rcases hc with ⟨h0, rfl⟩ | ⟨hne, rfl, hr⟩
      · exact h nb aa [] U V' hA (by simp [h0]) hUF
      · exact va_loop hz hp (W := W) hW.vl.arrA (fun b a ha => (hUF b).2.2.2.2.2.2.2 a (Or.inl ha))
          (fun abs V'' hA' hl => h nb aa abs U V'' hA' hl hUF) _ [] V' rfl
          (by simp; exact List.length_pos_iff.2 hne) hA hr

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS19
/-!
# q850 Task B (vr_sec): the io loop's state (`IH`) and what an iteration keeps (`ih_keep`)

* `uIO ip ibs obs ios`: the io entries' user ranges (in-block, then out-block unless in place).
* `IH … abs ia ibs obs pc W0 V`: the pair in the io loop with `|ibs| = |obs|` entries done; `W0` is the pair
  right after `ia`'s allocation and `str x0, [sp, #72]`. The user ranges are `uSec …` (the final ones once
  `|ibs| = |ios|`). Cells: `[ia + 24e] = obs[e]` (out), `[ia + 24e + 8] = ibs[e]` (in), `[+16] = ios[e]`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem uSec_eq (nl : Nat) (ads ios : List Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) :
    uSec nl ads ios ip nb aa ia abs ibs obs = uA nl nb aa ads abs ++ [(ia, 24 * ios.length)] ++ uIO ip ibs obs ios := by
  simp [uSec, uA, uIO]

theorem uIO_mem {ip : Bool} {ibs obs : List (BitVec 64)} {ios : List Nat} {e : Nat}
    (h : e < ibs.length) (h' : e < obs.length) (h'' : e < ios.length) :
    (ibs[e], ios[e]) ∈ uIO ip ibs obs ios ∧ (ip = false → (obs[e], ios[e]) ∈ uIO ip ibs obs ios) := by
  have hm : ((ibs[e], obs[e]), ios[e]) ∈ (ibs.zip obs).zip ios := by
    have := List.getElem_mem (l := (ibs.zip obs).zip ios) (n := e) (by simp; omega)
    simpa using this
  exact ⟨List.mem_flatMap.2 ⟨_, hm, by simp⟩, fun hip => List.mem_flatMap.2 ⟨_, hm, by simp [hip]⟩⟩

theorem li_split (adl iol : BitVec 64) (ads ios : List Nat) (nl : Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) :
    lsts adl iol ads ios ++ oBlks (uSec nl ads ios ip nb aa ia abs ibs obs) =
      (lsts adl iol ads ios ++ oBlks (uA nl nb aa ads abs ++ [(ia, 24 * ios.length)])) ++
        oBlks (uIO ip ibs obs ios) := by
  rw [uSec_eq]; simp [oBlks]

/-- **What an io iteration keeps**: a change confined to `ia`'s cell `i`. -/
theorem ih_keep (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol nb aa ia : BitVec 64}
    {ip : Bool} {abs ibs obs : List (BitVec 64)}
    (hr : LR H E C env p si (s b) (Y b)
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) O' Q' bb nn tt c w)
    (hlt : ibs.length < ios.length) (hlo : obs.length = ibs.length)
    {m m' m0 : Memory}
    (hk : KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24) m' m)
    (hkx : KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs ++ [(ia, 24 * ios.length)]))
      (InRange ia (24 * ios.length)) m m0)
    (hpi : ∀ e (h : e < ibs.length) (h' : e < ios.length),
      readLe m (ibs[e] - 8#64) 8 = max ios[e] 1 ∧
      readBytes m ibs[e] ios[e] = Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take e).sum) ios[e])
    (hpo : ip = false → ∀ e (h : e < obs.length) (h' : e < ios.length),
      readLe m (obs[e] - 8#64) 8 = max ios[e] 1)
    (hie : ∀ e (h : e < ibs.length) (h' : e < obs.length) (h'' : e < ios.length),
      m.read64 (ia + BitVec.ofNat 64 (24 * e)) = obs[e] ∧
      m.read64 (ia + BitVec.ofNat 64 (24 * e + 8)) = ibs[e] ∧
      m.read64 (ia + BitVec.ofNat 64 (24 * e + 16)) = BitVec.ofNat 64 ios[e]) :
    KX p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs ++ [(ia, 24 * ios.length)]))
      (InRange ia (24 * ios.length)) m' m0 ∧
    (∀ e (h : e < ibs.length) (h' : e < ios.length),
      readLe m' (ibs[e] - 8#64) 8 = max ios[e] 1 ∧
      readBytes m' ibs[e] ios[e] = Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take e).sum) ios[e]) ∧
    (ip = false → ∀ e (h : e < obs.length) (h' : e < ios.length),
      readLe m' (obs[e] - 8#64) 8 = max ios[e] 1) ∧
    (∀ e (h : e < ibs.length) (h' : e < obs.length) (h'' : e < ios.length),
      m'.read64 (ia + BitVec.ofNat 64 (24 * e)) = obs[e] ∧
      m'.read64 (ia + BitVec.ofNat 64 (24 * e + 8)) = ibs[e] ∧
      m'.read64 (ia + BitVec.ofNat 64 (24 * e + 16)) = BitVec.ofNat 64 ios[e]) := by
  have hr' := li_split adl iol ads ios (vs.getD 1 0) ip nb aa ia abs ibs obs ▸ hr
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by
    rw [uSec_eq]; simp
  have hbI := (vblk_bnd hz hr (List.mem_append_right _ (blk_mem_oBlks hmI))).1
  obtain ⟨hu8, hun, hue⟩ := Q850.Seal.blk_bnd0 hbI
  simp only at hu8 hun hue
  have hD : ∀ a, InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a → InRange ia (24 * ios.length) a := by
    intro a ha
    rw [ir_off (by omega)] at ha
    unfold InRange; omega
  have hA0 : ∀ a, InRange ia (24 * ios.length) a →
      InLive (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs ++ [(ia, 24 * ios.length)])) a :=
    fun a ha => ⟨_, List.mem_append_right _ (blk_mem_oBlks (e := (ia, 24 * ios.length)) (by simp)),
      (Q850.Seal.blk_parts0 hbI).1 a ha⟩
  have hsp := (li_split adl iol ads ios (vs.getD 1 0) ip nb aa ia abs ibs obs).symm
  have hblk : ∀ (x : BitVec 64) (l : Nat), (x, l) ∈ uIO ip ibs obs ios →
      readLe m' (x - 8#64) 8 = readLe m (x - 8#64) 8 ∧ readBytes m' x l = readBytes m x l := by
    intro x l hx
    have hmL : Q850.Seal.blk x l ∈ lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) :=
      hsp ▸ List.mem_append_right _ (blk_mem_oBlks (e := (x, l)) hx)
    exact bf_congr (vblk_bnd hz hr hmL).1 fun a ha => hk a (Or.inl ⟨_, hmL, ha⟩) fun hd =>
      ldisj hz hr' (hA0 a (hD a hd)) ⟨_, blk_mem_oBlks hx, ha⟩
  refine ⟨fun a ha hn => ?_, fun e h h' => ?_, fun hip e h h' => ?_, fun e h h' h'' => ?_⟩
  · exact (hk a (ha.imp (fun h => hsp ▸ inLive_app_l h) id) fun hd => hn (hD a hd)).trans (hkx a ha hn)
  · have hc := hblk _ _ (uIO_mem (ip := ip) h (by omega) h').1
    rw [hc.1, hc.2]; exact hpi e h h'
  · have hc := hblk _ _ ((uIO_mem (ip := ip) (by omega) h h').2 hip)
    rw [hc.1]; exact hpo hip e h h'
  · have hP : ∀ q, q + 8 ≤ 24 * ibs.length → ∀ i, i < 8 →
        (InRange ia (24 * ios.length) (ia + BitVec.ofNat 64 q + BitVec.ofNat 64 i) ∧
        ¬ InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 (ia + BitVec.ofNat 64 q + BitVec.ofNat 64 i)) := by
      intro q hq i hi
      have e1 := tn_add2 (u := ia) (k := q) (i := i) (by omega)
      refine ⟨?_, ?_⟩
      · unfold InRange; rw [e1]; omega
      · rw [ir_off (by omega), e1]; omega
    have hkp : ∀ a, (InRange ia (24 * ios.length) a ∧ ¬ InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a) →
        m'.read8 a = m.read8 a := fun a ⟨h1, h2⟩ =>
      hk a (Or.inl (hsp ▸ inLive_app_l (hA0 a h1))) h2
    rw [read64_congr hkp _ (hP (24 * e) (by omega)), read64_congr hkp _ (hP (24 * e + 8) (by omega)),
      read64_congr hkp _ (hP (24 * e + 16) (by omega))]
    exact hie e h h' h''

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS20
/-!
# q850 Task B (vr_sec): the head of an io-loop iteration (`vi_head`)

From `IH … ibs obs` at the loop head `0x1003274` (`i = |ibs| < |ios|`, `x22 = iol`, `x21 = i`):
`ldr x26, [x22, x21, lsl #3]` (`ios[i]`), `max ios[i] 1`, `OPENSSL_malloc` (the in-block `u`),
`mov x25, x0; mov x27, x0; cbz x0`, the read loop of `ios[i]` bytes into `u` (short input: `b` to
`exit(2)`), to `0x10032b8`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcI : Q850.Seal.MalCode 0x2280 0x2ea0#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem rcI : VRLCode 0x2290 27#5 26#5 0x28#64 0xbae8#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem vRI_cons {kind : Nat} {vs ios : List Nat} {ip : Bool} {i : Nat} (h : i < ios.length) :
    vRI kind vs ios ip i = oReq ios[i] :: ((if ip then [] else [oReq ios[i]]) ++ vRI kind vs ios ip (i + 1)) := by
  unfold vRI; rw [List.drop_eq_getElem_cons h, List.flatMap_cons]; simp only [List.cons_append, List.append_assoc]

/-- The io list's entry `i`, read from a memory agreeing with `w0` on the lists' blocks. -/
theorem ih_arr (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State} {ads ios : List Nat} {adl iol : BitVec 64}
    (hr : LR H E C env p si (s b) (Y b) (lsts adl iol ads ios ++ L2) O' Q' bb nn tt c w) {i : Nat}
    (hi : i < ios.length) {m w0 : Memory}
    (hm : ∀ a, InLive (lsts adl iol ads ios) a → m.read8 a = w0.read8 a) (harr : LArr w0 iol ios) :
    m.read64 (iol + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ios[i] ∧
      RwN w.mem (iol + BitVec.ofNat 64 (8 * i)) 8 := by
  have hn : ios.length ≠ 0 := by omega
  have he : (iol, 8 * lcap ios.length) ∈ lsts adl iol ads ios := by simp [lsts, lblk, hn]
  have hb := (vblk_bnd hz hr (List.mem_append_left _ he)).1
  simp only at hb
  have hc := lcap_le (Nat.pos_of_ne_zero hn)
  have hin : ∀ q, q < 8 → InRange iol (8 * lcap ios.length) (iol + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 q) :=
    fun q hq => by
      have e := tn_add2 (u := iol) (k := 8 * i) (i := q) (by omega)
      unfold InRange; rw [e]; constructor <;> omega
  refine ⟨?_, fun q hq => lx_rw hz hr (inLive_app_l ⟨_, he, hin q hq⟩)⟩
  rw [read64_congr (P := fun a => InLive (lsts adl iol ads ios) a) hm _ fun q hq => ⟨_, he, hin q hq⟩]
  exact harr i hi

/-- **The head of an io-loop iteration**. -/
theorem vi_head (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {W0 V : Bool → State}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (hA : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x1003274#64 W0 V)
    (hlt : ibs.length < ios.length)
    (h22 : ∀ b, (V b).regs.read 22#5 = iol) (h21 : ∀ b, (V b).regs.read 21#5 = BitVec.ofNat 64 ibs.length)
    (hrd : ∀ b, (V b).mem.read64 (iol + BitVec.ofNat 64 (8 * ibs.length)) = BitVec.ofNat 64 ios[ibs.length] ∧
      RwN (V b).mem (iol + BitVec.ofNat 64 (8 * ibs.length)) 8)
    (h : ∀ (u : BitVec 64) (V8 : Bool → State),
      VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length])])) 0x10032b8#64
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ [Q850.Seal.blk u ios[ibs.length]])
        p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum + ios[ibs.length]) V8 →
      CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ [Q850.Seal.blk u ios[ibs.length]])
        ((if ip then [] else [oReq ios[ibs.length]]) ++ vRI kind vs ios ip (ibs.length + 1)) →
      (∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
          (V8 b).regs.read r = (V b).regs.read r) ∧
        (V8 b).regs.read 25#5 = u ∧
        KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) (fun _ => False)
          (V8 b).mem (V b).mem ∧
        readLe (V8 b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
        readBytes (V8 b).mem u ios[ibs.length] =
          Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length]) →
      8 ≤ u.toNat → u.toNat + ios[ibs.length] ≤ 2 ^ 48 → (u - 8#64).toNat = u.toNat - 8 →
      TReach k (fun b => TokStop (s b)) V8 (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have bl : ios[ibs.length] ≤ 2 ^ 40 := by
    have := (vbnds hz hp).2.2.2 _ (List.getElem_mem hlt); simpa [maxLen] using this
  have hn48 := nios_bnd hz (lr_of_vr (hA.va.r false))
  have hcr := hA.cr
  rw [vRI_cons hlt] at hcr
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr 0#64
  have hV0 := vat_pc hA.va (show (0x1003274#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2274) by decide)
  -- ldr x26, [x22, x21, lsl #3]
  refine vL hz htl 0x2274 .W64 .X64 26#5 (.RegOffset (.gpr 22#5) (.gpr 21#5) .UXTX 3)
    (iol + BitVec.ofNat 64 (8 * ibs.length)) (BitVec.ofNat 64 ios[ibs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2274 (by decide) (by decide)) rfl (by decide) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, extendVal]
      rw [if_neg (by decide), if_neg (by decide), h22 b, h21 b, shl3 _ (by omega)])
    (fun b => canRead_rw (hrd b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hrd b).1)
    fun V1 hV1 r1 m1 => ?_
  -- cmp x26, #1
  refine vR hz htl 0x2278 (.addSubImm .W64 .SUBS .xzr (.gpr 26#5) 1#12 false) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2278 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 ios[ibs.length]) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2278 (by decide) (by decide)) hV1
    (fun b => by rw [exec_cmpi _ _ _ rfl, r1 b, rws, hV1.pc b, pc4]) (fun i hi => hV1.xi.low.1 i hi)
    (fun _ => rfl) (fun _ => rfl) fun V2 hV2 r2 m2 p2 => ?_
  -- csinc x0, x26, xzr, hi
  refine vR hz htl 0x227c (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 26#5) .xzr .HI)
    (fun b => (V2 b).regs.write 0#5 (BitVec.ofNat 64 (max ios[ibs.length] 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x227c + 4))) (fun b => (V2 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x227c (by decide) (by decide)) hV2
    (fun b => by
      have hx : (V2 b).regs.read 26#5 = BitVec.ofNat 64 ios[ibs.length] := by rw [r2 b, r1 b, rws]
      rw [exec_csincz _ _ _ _ rfl rfl, p2 b, hx, Q850.Seal.csinc_max _ (by omega), hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 0#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 _ => ?_
  -- bl OPENSSL_malloc
  refine vat_mal hz (M := fun a => ∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a)
    (fun a h => secU_live hz (lr_of_vr (hV3.r false)) h) htl mcI hV3
    (fun b => by rw [r3 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun u U hU hUf hu8 hun hue => ?_
  have hcr2 := (cr_pop hcr u).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
    u ios[ibs.length] p.b p.n p.t
  rw [e1, e2, e3] at hU
  have hu0 : u ≠ 0#64 := fun e => by rw [e] at hu8; simp at hu8
  have hU0 : ∀ b, (U b).regs.read 0#5 = u := fun b => (hUf b).1
  -- mov x25, x0
  refine vR hz htl 0x2284 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 25#5 u) (BitVec.ofNat 64 (0x1001000 + (0x2284 + 4)))
    (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2284 (by decide) (by decide)) hU
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hU0 b, hU.pc b, pc4])
    (pubR (R := fun b => (U b).regs) (fun i hi => hU.xi.low.1 i hi) 25#5 _)
    (fun hf => hU.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V5 hV5 r5 m5 _ => ?_
  -- mov x27, x0
  refine vR hz htl 0x2288 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (V5 b).regs.write 27#5 u) (BitVec.ofNat 64 (0x1001000 + (0x2288 + 4)))
    (fun b => (V5 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x2288 (by decide) (by decide)) hV5
    (fun b => by
      have hx : (V5 b).regs.read 0#5 = u := by rw [r5 b, rwn _ _ (by decide), hU0 b]
      rw [exec_movx _ _ _ rfl rfl, hx, hV5.pc b, pc4])
    (pubR (R := fun b => (V5 b).regs) (fun i hi => hV5.xi.low.1 i hi) 27#5 _)
    (fun hf => hV5.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V6 hV6 r6 m6 _ => ?_
  -- cbz x0 (not taken)
  refine vR hz htl 0x228c (.cbz .W64 false (.gpr 0#5) 0x58#64) (fun b => (V6 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x228c + 4))) (fun b => (V6 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x228c (by decide) (by decide)) hV6
    (fun b => by
      have hx : (V6 b).regs.read 0#5 = u := by
        rw [r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), hU0 b]
      rw [exec_cbz64 _ _ _ rfl, hx, if_neg hu0, hV6.pc b, pc4])
    (fun i hi => hV6.xi.low.1 i hi) (fun hf => hV6.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V7 hV7 r7 m7 _ => ?_
  -- the read loop
  have hbl : ∀ a, InRange u ios[ibs.length] a → InLive (lsts adl iol ads ios ++
      oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++ [Q850.Seal.blk u ios[ibs.length]]) a :=
    fun a ha => ⟨_, List.mem_append_right _ (List.mem_singleton_self _), by
      unfold Q850.Seal.blk InRange at *; simp only at *; rw [hue]; omega⟩
  have hM : ∀ a, (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a) →
      InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk u ios[ibs.length]]) a ∧ ¬ InImage a := fun a h =>
    ⟨inLive_app_l (secU_live hz (lr_of_vr (hV3.r false)) h).1, (secU_live hz (lr_of_vr (hV3.r false)) h).2⟩
  have hx26 : ∀ b, (V7 b).regs.read 26#5 = BitVec.ofNat 64 ios[ibs.length] := fun b => by
    rw [r7 b, r6 b, rwn _ _ (by decide), r5 b, rwn _ _ (by decide), (hUf b).2.1 26#5 (by decide) (by decide),
      r3 b, rwn _ _ (by decide), r2 b, r1 b, rws]
  refine vat_rd hz hM htl rcI (by decide) hun hbl hV7
    (fun b => by rw [r7 b, r6 b, rws]) hx26 ?_ ?_
  · intro V8 hV8 hD
    have hV8' := vat_pc (vat_smono hV8 secU_snoc) (show BitVec.ofNat 64 (0x1001000 + 0x2290) +
      0x28#64 = 0x10032b8#64 by decide)
    refine h u V8 hV8' hcr2 (fun b => ?_) hu8 hun hue
    obtain ⟨d1, d2, d3, d4⟩ := hD b
    have hr7 := lr_of_vr (hV7.r b)
    have hkr : KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
        (fun _ => False) (V8 b).mem (V7 b).mem :=
      kx_rd hz hr7 (R := InRange u ios[ibs.length])
        (fun a ha => ⟨_, List.mem_singleton_self _, by
          unfold Q850.Seal.blk InRange at *; simp only at *; rw [hue]; omega⟩) d3 _
    refine ⟨fun r h1 h2 h3 h4 h5 => ?_, ?_, fun a ha hd => ?_, ?_, d4⟩
    · rw [d1 r h1 h2 h5 h4, r7 b, r6 b, rwn _ _ h5, r5 b, rwn _ _ h3, (hUf b).2.1 r h1 h2, r3 b,
        rwn _ _ (fun e => by subst e; simp at h1), r2 b, r1 b, rwn _ _ h4]
    · rw [d1 25#5 (by decide) (by decide) (by decide) (by decide), r7 b, r6 b, rwn _ _ (by decide), r5 b, rws]
    · rw [hkr a ha hd, m7 b, m6 b, m5 b, (hUf b).2.2.1 a ha, m3 b, m2 b, m1 b]
    · have hbb := (vblk_bnd hz hr7 (List.mem_append_right _ (List.mem_singleton_self _))).1
      obtain ⟨-, pp2⟩ := Q850.Seal.blk_parts0 hbb
      rw [← (hUf b).2.2.2]
      refine readLe_congr fun q hq => ?_
      have hp1 := pp2 q hq
      rw [d3 _ hp1.2 (fun hs => ((hr7.lx _ (List.mem_append_right _ (List.mem_singleton_self _)) _ hp1.1).2.1)
        ((lfv hz).2.1 _ (scr_belowV hz hs)).1), m7 b, m6 b, m5 b]
  · intro d V' hd hV'
    refine vjmp hz htl 0x22b4 0xffffffffffffff68#64 rfl (by decide) (by decide)
      (Q850.Seal.nl_29 0x22b4 (by decide) (by decide)) hV' fun V'' hV'' => ?_
    refine vexit2 hz (M := fun a => (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs, InRange e.1 e.2 a) ∨
      InRange u d a) (fun a ha => ?_) (vat_pc hV'' (by decide))
    rcases ha with h | h
    · exact (hM a h).2
    · obtain ⟨e, he, hea⟩ := hbl a (by unfold InRange at *; omega)
      exact ((hV'.r false).lx e he a hea).2.2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS21
/-!
# q850 Task B (vr_sec): the out-block of an io entry (`vi_out`), helpers

* `uSec_snoc`: the user ranges with one more io entry.
* `mul24`, `exec_cbnzx` (`cbnz x` taken).
* `vi_out` (not in place, `0x10032cc`-`0x10032e0`): `ldr x8, [x22, x21, lsl #3]` (`ios[i]`), `max ios[i] 1`,
  `OPENSSL_malloc` (the out-block `ob`), `mov x25, x0`, `cbnz x0` → `0x100325c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem uSec_snoc (nl : Nat) (ads ios : List Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) (h : ibs.length < ios.length) (ho : obs.length = ibs.length)
    (x y : BitVec 64) :
    uSec nl ads ios ip nb aa ia abs (ibs ++ [x]) (obs ++ [y]) =
      uSec nl ads ios ip nb aa ia abs ibs obs ++ ((x, ios[ibs.length]) :: if ip then [] else [(y, ios[ibs.length])]) := by
  have hl : (ibs.zip obs).length < ios.length := by simp [ho]; omega
  unfold uSec
  rw [show (ibs ++ [x]).zip (obs ++ [y]) = ibs.zip obs ++ [(x, y)] by rw [List.zip_append (by omega)]; rfl,
    zip_snoc _ ios hl]
  simp [List.flatMap_append, List.append_assoc, ho]

theorem mcO : Q850.Seal.MalCode 0x22d8 0x2e48#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem mul24 (i : Nat) : BitVec.ofNat 64 i * BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod, Nat.mul_comm]

theorem exec_cbnzx (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

/-- **The out-block** (not in place). -/
theorem vi_out (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {W0 V : Bool → State}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (hA : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x1003274#64 W0 V)
    (hlt : ibs.length < ios.length) (harr0 : ∀ b, LArr (W0 b).mem iol ios) {u : BitVec 64} {c' : Nat}
    {T : Bool → State}
    (hT : VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length])])) 0x10032cc#64
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]])) c' T)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk u ios[ibs.length]]) (oReq ios[ibs.length] :: vRI kind vs ios ip (ibs.length + 1)))
    (h22 : ∀ b, (T b).regs.read 22#5 = iol) (h21 : ∀ b, (T b).regs.read 21#5 = BitVec.ofNat 64 ibs.length)
    (hkT : ∀ b a, InLive (lsts adl iol ads ios) a → (T b).mem.read8 a = (W0 b).mem.read8 a)
    (h : ∀ (ob : BitVec 64) (V' : Bool → State),
      VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length])])) 0x100325c#64
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]] ++ [Q850.Seal.blk ob ios[ibs.length]]) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]] ++ [Q850.Seal.blk ob ios[ibs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]] ++ [Q850.Seal.blk ob ios[ibs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]] ++ [Q850.Seal.blk ob ios[ibs.length]])) c' V' →
      CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]] ++ [Q850.Seal.blk ob ios[ibs.length]])
        (vRI kind vs ios ip (ibs.length + 1)) →
      (∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → (V' b).regs.read r = (T b).regs.read r) ∧
        (V' b).regs.read 25#5 = ob ∧
        (∀ a, InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]) a ∨ VFr p a → (V' b).mem.read8 a = (T b).mem.read8 a) ∧
        readLe (V' b).mem (ob - 8#64) 8 = max ios[ibs.length] 1) →
      8 ≤ ob.toNat → ob.toNat + ios[ibs.length] ≤ 2 ^ 48 → (ob - 8#64).toNat = ob.toNat - 8 →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) T (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have bl : ios[ibs.length] ≤ 2 ^ 40 := by
    have := (vbnds hz hp).2.2.2 _ (List.getElem_mem hlt); simpa [maxLen] using this
  have hn48 := nios_bnd hz (lr_of_vr (hA.va.r false))
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr 0#64
  have hT0 := vat_pc hT (show (0x10032cc#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x22cc) by decide)
  have hrd : ∀ b, (T b).mem.read64 (iol + BitVec.ofNat 64 (8 * ibs.length)) = BitVec.ofNat 64 ios[ibs.length] ∧
      RwN (T b).mem (iol + BitVec.ofNat 64 (8 * ibs.length)) 8 := fun b => by
    have hr := lr_of_vr (hT0.r b)
    rw [List.append_assoc] at hr
    exact ih_arr hz hr hlt (hkT b) (harr0 b)
  -- ldr x8, [x22, x21, lsl #3]
  refine vL hz htl 0x22cc .W64 .X64 8#5 (.RegOffset (.gpr 22#5) (.gpr 21#5) .UXTX 3)
    (iol + BitVec.ofNat 64 (8 * ibs.length)) (BitVec.ofNat 64 ios[ibs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x22cc (by decide) (by decide)) rfl (by decide) hT0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, extendVal]
      rw [if_neg (by decide), if_neg (by decide), h22 b, h21 b, shl3 _ (by omega)])
    (fun b => canRead_rw (hrd b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hrd b).1)
    fun V1 hV1 r1 m1 => ?_
  -- cmp x8, #1
  refine vR hz htl 0x22d0 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false) (fun b => (V1 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x22d0 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 ios[ibs.length]) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22d0 (by decide) (by decide)) hV1
    (fun b => by rw [exec_cmpi _ _ _ rfl, r1 b, rws, hV1.pc b, pc4]) (fun i hi => hV1.xi.low.1 i hi)
    (fun _ => rfl) (fun _ => rfl) fun V2 hV2 r2 m2 p2 => ?_
  -- csinc x0, x8, xzr, hi
  refine vR hz htl 0x22d4 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI)
    (fun b => (V2 b).regs.write 0#5 (BitVec.ofNat 64 (max ios[ibs.length] 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x22d4 + 4))) (fun b => (V2 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22d4 (by decide) (by decide)) hV2
    (fun b => by
      have hx : (V2 b).regs.read 8#5 = BitVec.ofNat 64 ios[ibs.length] := by rw [r2 b, r1 b, rws]
      rw [exec_csincz _ _ _ _ rfl rfl, p2 b, hx, Q850.Seal.csinc_max _ (by omega), hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 0#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 _ => ?_
  -- bl OPENSSL_malloc
  have hM : ∀ a, (∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length])],
      InRange e.1 e.2 a) → InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk u ios[ibs.length]]) a ∧ ¬ InImage a := fun a ha => by
    have hr := lr_of_vr (hV3.r false)
    rw [← la_snoc] at hr ⊢
    exact secU_live hz hr ha
  refine vat_mal hz (M := fun a => ∃ e ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++
      [(u, ios[ibs.length])], InRange e.1 e.2 a) hM htl mcO hV3
    (fun b => by rw [r3 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun ob U hU hUf hu8 hun hue => ?_
  have hcr2 := (cr_pop hcr ob).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
    [Q850.Seal.blk u ios[ibs.length]]) ob ios[ibs.length] p.b p.n p.t
  rw [e1, e2, e3] at hU
  have hu0 : ob ≠ 0#64 := fun e => by rw [e] at hu8; simp at hu8
  have hU0 : ∀ b, (U b).regs.read 0#5 = ob := fun b => (hUf b).1
  -- mov x25, x0
  refine vR hz htl 0x22dc (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0)
    (fun b => (U b).regs.write 25#5 ob) (BitVec.ofNat 64 (0x1001000 + (0x22dc + 4)))
    (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (Q850.Seal.nl_29 0x22dc (by decide) (by decide)) hU
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hU0 b, hU.pc b, pc4])
    (pubR (R := fun b => (U b).regs) (fun i hi => hU.xi.low.1 i hi) 25#5 _)
    (fun hf => hU.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V5 hV5 r5 m5 _ => ?_
  -- cbnz x0, 0x100325c
  refine vR hz htl 0x22e0 (.cbz .W64 true (.gpr 0#5) 0xffffffffffffff7c#64) (fun b => (V5 b).regs)
    0x100325c#64 (fun b => (V5 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22e0 (by decide) (by decide)) hV5
    (fun b => by
      have hx : (V5 b).regs.read 0#5 ≠ 0#64 := by rw [r5 b, rwn _ _ (by decide), hU0 b]; exact hu0
      rw [exec_cbnzx _ _ _ rfl hx, hV5.pc b,
        show BitVec.ofNat 64 (0x1001000 + (0x22dc + 4)) + 0xffffffffffffff7c#64 = 0x100325c#64 by decide])
    (fun i hi => hV5.xi.low.1 i hi) (fun hf => hV5.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V6 hV6 r6 m6 _ => ?_
  refine h ob V6 hV6 hcr2 (fun b => ⟨fun r h1 h2 h3 => ?_, ?_, fun a ha => ?_, ?_⟩) hu8 hun hue
  · rw [r6 b, r5 b, rwn _ _ h3, (hUf b).2.1 r h1 h2, r3 b, rwn _ _ (fun e => by subst e; simp at h1), r2 b, r1 b,
      rwn _ _ (fun e => by subst e; simp at h1)]
  · rw [r6 b, r5 b, rws]
  · rw [m6 b, m5 b, (hUf b).2.2.1 a ha, m3 b, m2 b, m1 b]
  · rw [m6 b, m5 b]; exact (hUf b).2.2.2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS22
/-!
# q850 Task B (vr_sec): the middle of an io-loop iteration (`vi_mid`)

From `0x10032b8` (in-block `u` read): `ldr x8, [sp, #72]` (`ia`), `madd x26, x21, x28, x8` (`ia + 24 i`),
`ldr w8, [x29, #-60]` (`!ip`), `str x25, [x26, #8]` (the in pointer), `cbz w8` → `0x100325c` in place (out =
`u`), else `vi_out` (out = a new block `ob`) → `0x100325c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The middle of an io-loop iteration**. -/
theorem vi_mid (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {W0 V : Bool → State}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (hA : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x1003274#64 W0 V)
    (hlt : ibs.length < ios.length)
    (h22 : ∀ b, (V b).regs.read 22#5 = iol) (h21 : ∀ b, (V b).regs.read 21#5 = BitVec.ofNat 64 ibs.length)
    (h28 : ∀ b, (V b).regs.read 28#5 = BitVec.ofNat 64 24)
    (hW48 : ∀ b, (W0 b).mem.read64 (vq p + BitVec.ofNat 64 0x48) = ia)
    (hW54 : ∀ b, (W0 b).mem.read32 (vq p + BitVec.ofNat 64 0x54) = if ip then 0#32 else 1#32)
    (harr0 : ∀ b, LArr (W0 b).mem iol ios) {u : BitVec 64} {V8 : Bool → State}
    (hV8 : VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length])])) 0x10032b8#64
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]]))
        (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum + ios[ibs.length]) V8)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
        [Q850.Seal.blk u ios[ibs.length]])
      ((if ip then [] else [oReq ios[ibs.length]]) ++ vRI kind vs ios ip (ibs.length + 1)))
    (hD : ∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
          (V8 b).regs.read r = (V b).regs.read r) ∧
        (V8 b).regs.read 25#5 = u ∧
        KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) (fun _ => False)
          (V8 b).mem (V b).mem ∧
        readLe (V8 b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
        readBytes (V8 b).mem u ios[ibs.length] =
          Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length])
    (hub : 8 ≤ u.toNat ∧ u.toNat + ios[ibs.length] ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8)
    (h : ∀ (o : BitVec 64) (V' : Bool → State), (ip = true → o = u) →
      VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))) 0x100325c#64
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum + ios[ibs.length]) V' →
      CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])))
        (vRI kind vs ios ip (ibs.length + 1)) →
      (∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
          (V' b).regs.read r = (V b).regs.read r) ∧
        (V' b).regs.read 25#5 = o ∧
        (V' b).regs.read 26#5 = ia + BitVec.ofNat 64 (24 * ibs.length) ∧
        KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
          (InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24) (V' b).mem (V b).mem ∧
        readLe (V' b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
        readBytes (V' b).mem u ios[ibs.length] =
          Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length] ∧
        (ip = false → readLe (V' b).mem (o - 8#64) 8 = max ios[ibs.length] 1) ∧
        (V' b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) = u) →
      (8 ≤ o.toNat ∧ o.toNat + ios[ibs.length] ≤ 2 ^ 48 ∧ (o - 8#64).toNat = o.toNat - 8) →
      TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V8 (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := nios_bnd hz (lr_of_vr (hA.va.r false))
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by rw [uSec_eq]; simp
  have hbI : 8 ≤ ia.toNat ∧ ia.toNat + 24 * ios.length ≤ 2 ^ 48 := ⟨(hA.ub _ hmI).1, (hA.ub _ hmI).2.1⟩
  have hcl : ∀ q r, q + r < 24 * ios.length →
      InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
        (ia + BitVec.ofNat 64 q + BitVec.ofNat 64 r) := fun q r hq =>
    ur_live hz (lr_of_vr (hA.va.r false)) hmI (by
      show InRange ia (24 * ios.length) _; unfold InRange; rw [tn_add2 (by omega)]; omega)
  have hiaL : ∀ b a, InRange ia (24 * ios.length) a →
      InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a := fun b a ha =>
    inLive_app_r (ur_in hz (lr_of_vr (hA.va.r b)) hmI ha)
  have hc8 : ∀ a, InRange (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) 8 a →
      InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a := fun a ha => by
    rw [ir_off (by omega)] at ha; rw [ir_off (by omega)]; omega
  have hc24 : ∀ a, InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a → InRange ia (24 * ios.length) a :=
    fun a ha => by rw [ir_off (by omega)] at ha; unfold InRange; omega
  have t8 : (ia + BitVec.ofNat 64 (24 * ibs.length + 8)).toNat + 8 ≤ 2 ^ 64 := by rw [tn_add (by omega)]; omega
  -- frame bytes: as at `W0`
  have hfrV : ∀ b a, VFr p a → (V8 b).mem.read8 a = (W0 b).mem.read8 a := fun b a ha =>
    ((hD b).2.2.1 a (Or.inr ha) id).trans (hA.kx b a (Or.inr ha) fun h' =>
      vfr_nblk hz (lr_of_vr (hA.va.r b)) ha (hiaL b a h'))
  have hV8' := vat_pc hV8 (show (0x10032b8#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x22b8) by decide)
  have d1 := fun b => (hD b).1
  -- ldr x8, [sp, #72]
  refine vL hz htl 0x22b8 .W64 .X64 8#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl (by decide)
    (by decide) (Q850.Seal.nl_29 0x22b8 (by decide) (by decide)) rfl (by decide) hV8'
    (fun b => vspal hz (fun b => (hV8'.r b).sp) b _) (fun b => vspea (fun b => (hV8'.r b).sp) b 0x48)
    (fun b => canRead_rw (vfrw hz hV8' b 0x48 (by decide)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [read64_congr (P := VFr p) (hfrV b) _ fun i hi =>
        ⟨0x48 + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩]
      exact hW48 b)
    fun V9 hV9 r9 m9 => ?_
  -- madd x26, x21, x28, x8
  refine vR hz htl 0x22bc (.dataProc3 .W64 .MADD (.gpr 26#5) (.gpr 21#5) (.gpr 28#5) (.gpr 8#5))
    (fun b => (V9 b).regs.write 26#5 (ia + BitVec.ofNat 64 (24 * ibs.length)))
    (BitVec.ofNat 64 (0x1001000 + (0x22bc + 4))) (fun b => (V9 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22bc (by decide) (by decide)) hV9
    (fun b => by
      have hx : (V9 b).regs.read 8#5 + (V9 b).regs.read 21#5 * (V9 b).regs.read 28#5 =
          ia + BitVec.ofNat 64 (24 * ibs.length) := by
        rw [r9 b, rws, rwn _ _ (by decide), rwn _ _ (by decide),
          d1 b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide),
          d1 b 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), h21 b, h28 b, mul24]
      rw [exec_madd' _ _ _ _ _ rfl rfl rfl rfl, hx, hV9.pc b, pc4])
    (pubR (R := fun b => (V9 b).regs) (fun i hi => hV9.xi.low.1 i hi) 26#5 _)
    (fun hf => hV9.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V10 hV10 r10 m10 _ => ?_
  -- ldr w8, [x29, #-60]
  have h54 : ∀ b, (V10 b).mem.read32 (vq p + BitVec.ofNat 64 0x54) = if ip then 0#32 else 1#32 := fun b => by
    rw [m10 b, m9 b, read32_congr (P := VFr p) (hfrV b) _ fun i hi =>
      ⟨0x54 + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩]
    exact hW54 b
  refine vL hz htl 0x22c0 .W32 .W32 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc4#64)
    (vq p + BitVec.ofNat 64 0x54) (if ip then 0#64 else 1#64) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x22c0 (by decide) (by decide)) rfl (by decide) hV10
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV10.x29 b) b 0x54 _ (by decide))
    (fun b => canRead_rw fun i hi => vfrw hz hV10 b 0x54 (by decide) i (by
      have : MemWidth.W32.bytes = 4 := rfl; omega))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [h54 b]; cases ip <;> decide)
    fun V11 hV11 r11 m11 => ?_
  -- str x25, [x26, #8]
  refine vSh hz htl 0x22c4 (.gpr 25#5) (.Offset (.gpr 26#5) 8#64) (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) u
    rfl (by decide) (by decide) (Q850.Seal.nl_29 0x22c4 (by decide) (by decide)) hV11
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [if_neg (by decide), r11 b, rwn _ _ (by decide), r10 b, rws, BitVec.add_assoc, ← BitVec.ofNat_add])
    (fun b => by
      rw [rd64r _ _ rfl, r11 b, rwn _ _ (by decide), r10 b, rwn _ _ (by decide), r9 b, rwn _ _ (by decide),
        (hD b).2.1])
    (fun q hq => inLive_app_l (hcl _ _ (by omega)))
    fun V12 hV12 r12 m12 p12 => ?_
  -- what holds at `V12` either way
  have hm12 : ∀ b, (V12 b).mem = ((V8 b).mem).write64 (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) u := fun b => by
    rw [m12 b, m11 b, m10 b, m9 b]
  have hk12 : ∀ b, KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24) (V12 b).mem (V b).mem := fun b a ha hd => by
    rw [hm12 b, kw64 t8 _ _ (fun h => hd (hc8 a h)), (hD b).2.2.1 a ha id]
  have hbk12 : ∀ b a, InRange (Q850.Seal.blk u ios[ibs.length]).1 (Q850.Seal.blk u ios[ibs.length]).2 a →
      (V12 b).mem.read8 a = (V8 b).mem.read8 a := fun b a ha => by
    have hna : ¬ InRange ia (24 * ios.length) a := fun h' =>
      ldisj hz (lr_of_vr (hV8.r b)) (hiaL b a h') ⟨_, List.mem_singleton_self _, ha⟩
    rw [hm12 b, kw64 t8 _ _ (fun h => hna (hc24 a (hc8 a h)))]
  have hin12 : ∀ b, readLe (V12 b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
      readBytes (V12 b).mem u ios[ibs.length] =
        Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length] := fun b => by
    have hbb := (vblk_bnd hz (lr_of_vr (hV8.r b)) (List.mem_append_right _ (List.mem_singleton_self _))).1
    have hc := bf_congr hbb (hbk12 b)
    rw [hc.1, hc.2]; exact ⟨(hD b).2.2.2.1, (hD b).2.2.2.2⟩
  have hc12 : ∀ b, (V12 b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) = u := fun b => by
    rw [hm12 b, read64_write64_same]
  have hreg12 : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
      (V12 b).regs.read r = (V b).regs.read r := fun b r h1 h2 h3 h4 h5 => by
    rw [r12 b, r11 b, rwn _ _ (fun e => by subst e; simp at h1), r10 b, rwn _ _ h4, r9 b,
      rwn _ _ (fun e => by subst e; simp at h1), d1 b r h1 h2 h3 h4 h5]
  have h25 : ∀ b, (V12 b).regs.read 25#5 = u := fun b => by
    rw [r12 b, r11 b, rwn _ _ (by decide), r10 b, rwn _ _ (by decide), r9 b, rwn _ _ (by decide), (hD b).2.1]
  have h26 : ∀ b, (V12 b).regs.read 26#5 = ia + BitVec.ofNat 64 (24 * ibs.length) := fun b => by
    rw [r12 b, r11 b, rwn _ _ (by decide), r10 b, rws]
  -- cbz w8, 0x100325c
  have hr8 : ∀ b, ((V12 b).readReg .W32 (.gpr 8#5) == 0#64) = ip := fun b => by
    have hx : (V12 b).regs.read 8#5 = if ip then 0#64 else 1#64 := by rw [r12 b, r11 b, rws]
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
      show ((8#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false, hx]
    cases ip <;> decide
  refine vR hz htl 0x22c8 (.cbz .W32 false (.gpr 8#5) 0xffffffffffffff94#64) (fun b => (V12 b).regs)
    (if ip then 0x100325c#64 else 0x10032cc#64) (fun b => (V12 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x22c8 (by decide) (by decide)) hV12
    (fun b => by
      rw [exec_cbz32, hr8 b, hV12.pc b]
      cases ip
      · simp only [Bool.false_eq_true, if_false]; rfl
      · simp only [if_true]; rfl)
    (fun i hi => hV12.xi.low.1 i hi) (fun hf => hV12.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V13 hV13 r13 m13 _ => ?_
  have hho := hA.lo
  rcases Bool.eq_false_or_eq_true ip with hip | hip
  · -- in place: out = in
    rw [if_pos hip] at hV13
    have eU := uSec_snoc (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs hlt hho u u
    rw [if_pos hip] at eU
    have eL := la_snoc (lsts adl iol ads ios) (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) u ios[ibs.length]
    rw [if_pos hip, List.nil_append] at hcr
    refine h u V13 (fun _ => rfl) (by rw [eU, eL]; exact hV13) (by rw [eU, eL]; exact hcr)
      (fun b => ⟨fun r h1 h2 h3 h4 h5 => ?_, ?_, ?_, fun a ha hd => ?_, ?_, ?_, fun hf => ?_, ?_⟩) hub
    · rw [r13 b, hreg12 b r h1 h2 h3 h4 h5]
    · rw [r13 b, h25 b]
    · rw [r13 b, h26 b]
    · rw [m13 b]; exact hk12 b a ha hd
    · rw [m13 b]; exact (hin12 b).1
    · rw [m13 b]; exact (hin12 b).2
    · rw [hip] at hf; cases hf
    · rw [m13 b]; exact hc12 b
  · -- not in place: a new out-block
    rw [if_neg (by simp [hip])] at hV13
    rw [if_neg (by simp [hip]), List.singleton_append] at hcr
    have hkT : ∀ b a, InLive (lsts adl iol ads ios) a → (V13 b).mem.read8 a = (W0 b).mem.read8 a := fun b a ha => by
      have hna : ¬ InRange ia (24 * ios.length) a := fun h' =>
        ldisj hz (lr_of_vr (hA.va.r b)) ha (ur_in hz (lr_of_vr (hA.va.r b)) hmI h')
      rw [m13 b, hk12 b a (Or.inl (inLive_app_l ha)) (fun h' => hna (hc24 a h')),
        hA.kx b a (Or.inl (inLive_app_l ha)) hna]
    refine vi_out hz hp hA hlt harr0 hV13 hcr
      (fun b => by rw [r13 b, hreg12 b 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), h22 b])
      (fun b => by rw [r13 b, hreg12 b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), h21 b])
      hkT fun ob V' hV' hcr' hf' hb8 hbn hbe => ?_
    have eU : uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [ob]) =
        uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length]), (ob, ios[ibs.length])] := by
      rw [uSec_snoc _ _ _ _ _ _ _ _ _ _ hlt hho u ob]; simp [hip]
    have eL : lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++
        [(u, ios[ibs.length]), (ob, ios[ibs.length])]) =
        lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) ++
          [Q850.Seal.blk u ios[ibs.length]] ++ [Q850.Seal.blk ob ios[ibs.length]] := by simp [oBlks]
    have hsub : (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(u, ios[ibs.length])])).Sub
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++
          [(u, ios[ibs.length]), (ob, ios[ibs.length])])) :=
      ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ha.elim Or.inl fun ⟨e, he, hea⟩ =>
        Or.inr ⟨e, List.mem_append.2 ((List.mem_append.1 he).imp id fun h => by
          rw [List.mem_singleton] at h; subst h; simp), hea⟩⟩
    refine h ob V' (fun ht => absurd (ht.symm.trans hip) (by decide))
      (by rw [eU, eL]; exact vat_smono hV' hsub) (by rw [eU, eL]; exact hcr')
      (fun b => ⟨fun r h1 h2 h3 h4 h5 => ?_, ?_, ?_, fun a ha hd => ?_, ?_, ?_, fun _ => ?_, ?_⟩) ⟨hb8, hbn, hbe⟩
    · rw [(hf' b).1 r h1 h2 h3, r13 b, hreg12 b r h1 h2 h3 h4 h5]
    · exact (hf' b).2.1
    · rw [(hf' b).1 26#5 (by decide) (by decide) (by decide), r13 b, h26 b]
    · rw [(hf' b).2.2.1 a (ha.imp inLive_app_l id), m13 b]; exact hk12 b a ha hd
    · have hbb := (vblk_bnd hz (lr_of_vr (hV8.r b)) (List.mem_append_right _ (List.mem_singleton_self _))).1
      have hc := bf_congr hbb fun a ha => ((hf' b).2.2.1 a (Or.inl ⟨_, List.mem_append_right _
        (List.mem_singleton_self _), ha⟩)).trans (by rw [m13 b])
      rw [hc.1]; exact (hin12 b).1
    · have hbb := (vblk_bnd hz (lr_of_vr (hV8.r b)) (List.mem_append_right _ (List.mem_singleton_self _))).1
      have hc := bf_congr hbb fun a ha => ((hf' b).2.2.1 a (Or.inl ⟨_, List.mem_append_right _
        (List.mem_singleton_self _), ha⟩)).trans (by rw [m13 b])
      rw [hc.2]; exact (hin12 b).2
    · exact (hf' b).2.2.2
    · rw [read64_congr (P := fun a => InLive (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a)
        (fun a ha => ((hf' b).2.2.1 a (Or.inl (inLive_app_l ha))).trans (by rw [m13 b])) _
        fun q hq => hcl _ _ (by omega)]
      exact hc12 b

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS23
/-!
# q850 Task B (vr_sec): one more io entry (`ih_snoc`)

`IH … (ibs ++ [u]) (obs ++ [o]) pc` from the facts at the end of an io iteration.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **One more io entry**. -/
theorem ih_snoc (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {W0 V : Bool → State} {pc0 pc : BitVec 64}
    (hA : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs pc0 W0 V)
    (hlt : ibs.length < ios.length) {u o : BitVec 64} (hou : ip = true → o = u) {V' : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))) pc
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum + ios[ibs.length]) V')
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])))
        (vRI kind vs ios ip (ibs.length + 1)))
    (hrg : ∀ b, (V' b).regs.read 19#5 = (V b).regs.read 19#5 ∧ (V' b).regs.read 20#5 = (V b).regs.read 20#5 ∧
      (V' b).regs.read 24#5 = (V b).regs.read 24#5 ∧ (V' b).regs.read 23#5 = (V b).regs.read 23#5)
    (hk : ∀ b, KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24) (V' b).mem (V b).mem)
    (hnew : ∀ b, readLe (V' b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
      readBytes (V' b).mem u ios[ibs.length] =
        Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length])
    (hout : ip = false → ∀ b, readLe (V' b).mem (o - 8#64) 8 = max ios[ibs.length] 1)
    (hcell : ∀ b, (V' b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length)) = o ∧
      (V' b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) = u ∧
      (V' b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 16)) = BitVec.ofNat 64 ios[ibs.length])
    (hu : 8 ≤ u.toNat ∧ u.toNat + ios[ibs.length] ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8)
    (ho : 8 ≤ o.toNat ∧ o.toNat + ios[ibs.length] ≤ 2 ^ 48 ∧ (o - 8#64).toNat = o.toNat - 8) :
    IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]) pc W0 V' := by
  have hho := hA.lo
  have eU := uSec_snoc (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs hlt hho u o
  have hK : ∀ b, _ := fun b => ih_keep hz (lr_of_vr (hA.va.r b)) hlt hho (hk b) (hA.kx b) (hA.pi b)
    (fun hip => hA.po hip b) (hA.ie b)
  refine ⟨by simp; omega, by simp [hho], fun hip => by rw [hA.oi hip, hou hip], ?_, ?_,
    fun b => (hrg b).1.trans (hA.x19 b), fun b => (hrg b).2.1.trans (hA.x20 b),
    fun b => (hrg b).2.2.1.trans (hA.x24 b), fun b => (hrg b).2.2.2.trans (hA.x23 b), fun b => (hK b).1,
    ?_, fun b e h h' => ?_, fun hip b e h h' => ?_, fun b e h h' h'' => ?_⟩
  · rw [List.length_append, List.length_singleton, take_succ_sum _ _ hlt, ← Nat.add_assoc]; exact hW
  · rw [List.length_append, List.length_singleton]; exact hcr
  · rw [eU]
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hA.ub e he
    · rcases List.mem_cons.1 he with rfl | he
      · exact hu
      · split at he
        · simp at he
        · rw [List.mem_singleton] at he; subst he; exact ho
  · rcases Nat.lt_or_ge e ibs.length with hl | hl
    · rw [getElem_snoc_lt _ _ hl]; exact (hK b).2.1 e hl h'
    · have he : e = ibs.length := by simp at h; omega
      subst he
      rw [getElem_snoc_eq]; exact hnew b
  · rcases Nat.lt_or_ge e obs.length with hl | hl
    · rw [getElem_snoc_lt _ _ hl]; exact (hK b).2.2.1 hip e hl h'
    · have he : e = obs.length := by simp at h; omega
      subst he
      rw [getElem_snoc_eq]
      have e : ios[obs.length] = ios[ibs.length] := by simp [hho]
      rw [e]; exact hout hip b
  · rcases Nat.lt_or_ge e ibs.length with hl | hl
    · rw [getElem_snoc_lt _ _ hl, getElem_snoc_lt _ _ (by omega)]; exact (hK b).2.2.2 e hl (by omega) h''
    · have he : e = ibs.length := by simp at h; omega
      subst he
      have e : (obs ++ [o])[ibs.length] = o := by simp [hho]
      rw [getElem_snoc_eq, e]
      exact ⟨(hcell b).1, (hcell b).2.1, (hcell b).2.2⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS24
/-!
# q850 Task B (vr_sec): the tail of an io-loop iteration (`vi_tail`)

From `0x100325c` (in-block `u`, out `o`, `x26 = ia + 24 i`): `str x25, [x26]` (out), `ldr x8, [x22, x21, lsl #3]`,
`add x21, x21, #1`, `cmp x21, x23`, `str x8, [x26, #16]` (len), `b.eq 0x10032ec`: `IH … (ibs ++ [u]) (obs ++ [o])`
at the loop head `0x1003274` (more entries) or at `0x10032ec` (done).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The tail of an io-loop iteration**. -/
theorem vi_tail (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {W0 V : Bool → State}
    (hA : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x1003274#64 W0 V)
    (hlt : ibs.length < ios.length)
    (h22 : ∀ b, (V b).regs.read 22#5 = iol) (h21 : ∀ b, (V b).regs.read 21#5 = BitVec.ofNat 64 ibs.length)
    (h28 : ∀ b, (V b).regs.read 28#5 = BitVec.ofNat 64 24)
    (harr0 : ∀ b, LArr (W0 b).mem iol ios) {u o : BitVec 64} (hou : ip = true → o = u) {V' : Bool → State}
    (hV' : VAt H E C env p (vs.getD 0 0) kind s Y
        (secU p (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))) 0x100325c#64
        (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))) p.O p.Q
        (p.b - Q850.Seal.costP (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (p.n - Q850.Seal.costC (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (p.t - Q850.Seal.costB (lsts adl iol ads ios ++
          oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]))))
        (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum + ios[ibs.length]) V')
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])))
        (vRI kind vs ios ip (ibs.length + 1)))
    (hf : ∀ b, (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
          (V' b).regs.read r = (V b).regs.read r) ∧
        (V' b).regs.read 25#5 = o ∧
        (V' b).regs.read 26#5 = ia + BitVec.ofNat 64 (24 * ibs.length) ∧
        KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
          (InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24) (V' b).mem (V b).mem ∧
        readLe (V' b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
        readBytes (V' b).mem u ios[ibs.length] =
          Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length] ∧
        (ip = false → readLe (V' b).mem (o - 8#64) 8 = max ios[ibs.length] 1) ∧
        (V' b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) = u)
    (hu : 8 ≤ u.toNat ∧ u.toNat + ios[ibs.length] ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8)
    (ho : 8 ≤ o.toNat ∧ o.toNat + ios[ibs.length] ≤ 2 ^ 48 ∧ (o - 8#64).toNat = o.toNat - 8)
    (hnext : ∀ V'', IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])
        0x1003274#64 W0 V'' →
      (∀ b, (V'' b).regs.read 22#5 = iol ∧ (V'' b).regs.read 21#5 = BitVec.ofNat 64 (ibs.length + 1) ∧
        (V'' b).regs.read 28#5 = BitVec.ofNat 64 24) →
      ibs.length + 1 < ios.length →
      TReach k (fun b => TokStop (s b)) V'' (Q810D.TokGoalX H E C env p s))
    (hdone : ∀ V'', IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])
        0x10032ec#64 W0 V'' → ibs.length + 1 = ios.length →
      TReach k (fun b => TokStop (s b)) V'' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := nios_bnd hz (lr_of_vr (hA.va.r false))
  have hho := hA.lo
  have eU := uSec_snoc (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs hlt hho u o
  have hsplit : lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])) =
      (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) ++
        oBlks ((u, ios[ibs.length]) :: if ip then [] else [(o, ios[ibs.length])]) := by
    rw [eU, oBlks_app, List.append_assoc]
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by rw [uSec_eq]; simp
  have hmI' : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o]) := by
    rw [eU]; exact List.mem_append_left _ hmI
  have hbI : 8 ≤ ia.toNat ∧ ia.toNat + 24 * ios.length ≤ 2 ^ 48 := ⟨(hA.ub _ hmI).1, (hA.ub _ hmI).2.1⟩
  have hiaL : ∀ b a, InRange ia (24 * ios.length) a →
      InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) a := fun b a ha =>
    inLive_app_r (ur_in hz (lr_of_vr (hA.va.r b)) hmI ha)
  have hcl : ∀ q r, q + r < 24 * ios.length →
      InLive (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs (ibs ++ [u]) (obs ++ [o])))
        (ia + BitVec.ofNat 64 q + BitVec.ofNat 64 r) := fun q r hq =>
    ur_live hz (lr_of_vr (hV'.r false)) hmI' (by
      show InRange ia (24 * ios.length) _; unfold InRange; rw [tn_add2 (by omega)]; omega)
  have hc0 : ∀ a, InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 8 a →
      InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a := fun a ha => by unfold InRange at *; omega
  have hc16 : ∀ a, InRange (ia + BitVec.ofNat 64 (24 * ibs.length + 16)) 8 a →
      InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a := fun a ha => by
    rw [ir_off (by omega)] at ha; rw [ir_off (by omega)]; omega
  have hc24 : ∀ a, InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a → InRange ia (24 * ios.length) a :=
    fun a ha => by rw [ir_off (by omega)] at ha; unfold InRange; omega
  have t0 : (ia + BitVec.ofNat 64 (24 * ibs.length)).toNat + 8 ≤ 2 ^ 64 := by rw [tn_add (by omega)]; omega
  have t16 : (ia + BitVec.ofNat 64 (24 * ibs.length + 16)).toNat + 8 ≤ 2 ^ 64 := by rw [tn_add (by omega)]; omega
  have hV0 := vat_pc hV' (show (0x100325c#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x225c) by decide)
  have d1 := fun b => (hf b).1
  -- str x25, [x26]
  refine vSh hz htl 0x225c (.gpr 25#5) (.Offset (.gpr 26#5) 0#64) (ia + BitVec.ofNat 64 (24 * ibs.length)) o
    rfl (by decide) (by decide) (Q850.Seal.nl_29 0x225c (by decide) (by decide)) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [if_neg (by decide), (hf b).2.2.1, BitVec.add_zero])
    (fun b => by rw [rd64r _ _ rfl, (hf b).2.1])
    (fun q hq => hcl _ _ (by omega))
    fun V1 hV1 r1 m1 p1 => ?_
  -- ldr x8, [x22, x21, lsl #3]
  have hx22 : ∀ b, (V1 b).regs.read 22#5 = iol := fun b => by
    rw [r1 b, d1 b 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), h22 b]
  have hx21 : ∀ b, (V1 b).regs.read 21#5 = BitVec.ofNat 64 ibs.length := fun b => by
    rw [r1 b, d1 b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), h21 b]
  have hrd : ∀ b, (V1 b).mem.read64 (iol + BitVec.ofNat 64 (8 * ibs.length)) = BitVec.ofNat 64 ios[ibs.length] ∧
      RwN (V1 b).mem (iol + BitVec.ofNat 64 (8 * ibs.length)) 8 := fun b => by
    refine ih_arr hz (lr_of_vr (hV1.r b)) hlt (fun a ha => ?_) (harr0 b)
    have hna : ¬ InRange ia (24 * ios.length) a := fun h' =>
      ldisj hz (lr_of_vr (hA.va.r b)) ha (ur_in hz (lr_of_vr (hA.va.r b)) hmI h')
    rw [m1 b, kw64 t0 _ _ (fun h' => hna (hc24 a (hc0 a h'))),
      (hf b).2.2.2.1 a (Or.inl (inLive_app_l ha)) (fun h' => hna (hc24 a h')),
      hA.kx b a (Or.inl (inLive_app_l ha)) hna]
  refine vL hz htl 0x2260 .W64 .X64 8#5 (.RegOffset (.gpr 22#5) (.gpr 21#5) .UXTX 3)
    (iol + BitVec.ofNat 64 (8 * ibs.length)) (BitVec.ofNat 64 ios[ibs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2260 (by decide) (by decide)) rfl (by decide) hV1
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, extendVal]
      rw [if_neg (by decide), if_neg (by decide), hx22 b, hx21 b, shl3 _ (by omega)])
    (fun b => canRead_rw (hrd b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hrd b).1)
    fun V2 hV2 r2 m2 => ?_
  -- add x21, x21, #1
  refine vR hz htl 0x2264 (.addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 1#12 false)
    (fun b => (V2 b).regs.write 21#5 (BitVec.ofNat 64 (ibs.length + 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x2264 + 4))) (fun b => (V2 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2264 (by decide) (by decide)) hV2
    (fun b => by
      have hx : (V2 b).regs.read 21#5 = BitVec.ofNat 64 ibs.length := by rw [r2 b, rwn _ _ (by decide), hx21 b]
      rw [exec_addi _ _ _ _ rfl rfl, hx, ofNat_succ12, hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 21#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
    fun V3 hV3 r3 m3 p3 => ?_
  -- cmp x21, x23
  have hx23 : ∀ b, (V3 b).regs.read 23#5 = BitVec.ofNat 64 ios.length := fun b => by
    rw [r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b,
      d1 b 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hA.x23 b]
  refine vR hz htl 0x2268 (.addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr 23#5) .LSL 0) (fun b => (V3 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2268 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (ibs.length + 1)) (BitVec.ofNat 64 ios.length)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2268 (by decide) (by decide)) hV3
    (fun b => by
      have hx : (V3 b).regs.read 21#5 = BitVec.ofNat 64 (ibs.length + 1) := by rw [r3 b, rws]
      rw [exec_cmpx _ _ _ rfl rfl, hx, hx23 b, hV3.pc b, pc4])
    (fun i hi => hV3.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V4 hV4 r4 m4 p4 => ?_
  -- str x8, [x26, #16]
  refine vSh hz htl 0x226c (.gpr 8#5) (.Offset (.gpr 26#5) 0x10#64) (ia + BitVec.ofNat 64 (24 * ibs.length + 16))
    (BitVec.ofNat 64 ios[ibs.length]) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x226c (by decide) (by decide)) hV4
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      rw [if_neg (by decide), r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b, (hf b).2.2.1,
        BitVec.add_assoc, ← BitVec.ofNat_add])
    (fun b => by rw [rd64r _ _ rfl, r4 b, r3 b, rwn _ _ (by decide), r2 b, rws])
    (fun q hq => hcl _ _ (by omega))
    fun V5 hV5 r5 m5 p5 => ?_
  -- b.eq 0x10032ec
  have hcnd : ConditionHolds .EQ (cmp64 (BitVec.ofNat 64 (ibs.length + 1)) (BitVec.ofNat 64 ios.length)) =
      decide (ibs.length + 1 = ios.length) := by
    rw [show ConditionHolds .EQ (cmp64 (BitVec.ofNat 64 (ibs.length + 1)) (BitVec.ofNat 64 ios.length)) =
      (cmp64 (BitVec.ofNat 64 (ibs.length + 1)) (BitVec.ofNat 64 ios.length)).z from rfl, cmp64_z]
    exact decide_eq_decide.2 (ofNat_eq_iff (by omega) (by omega))
  refine vR hz htl 0x2270 (.bCond .EQ 0x7c#64) (fun b => (V5 b).regs)
    (if ibs.length + 1 = ios.length then 0x10032ec#64 else 0x1003274#64) (fun b => (V5 b).pstate) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2270 (by decide) (by decide)) hV5
    (fun b => by
      rw [exec_bcond', p5 b, p4 b, hcnd, hV5.pc b]
      by_cases hn : ibs.length + 1 = ios.length
      · simp only [hn, decide_true, if_true]; rfl
      · simp only [hn, decide_false, Bool.false_eq_true, if_false]; rfl)
    (fun i hi => hV5.xi.low.1 i hi) (fun hf => hV5.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V6 hV6 r6 m6 _ => ?_
  -- the facts for `IH (ibs ++ [u]) (obs ++ [o])`
  have hm6 : ∀ b, (V6 b).mem = (((V' b).mem).write64 (ia + BitVec.ofNat 64 (24 * ibs.length)) o).write64
      (ia + BitVec.ofNat 64 (24 * ibs.length + 16)) (BitVec.ofNat 64 ios[ibs.length]) := fun b => by
    rw [m6 b, m5 b, m4 b, m3 b, m2 b, m1 b]
  have hreg : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 21#5 → r ≠ 25#5 → r ≠ 26#5 → r ≠ 27#5 →
      (V6 b).regs.read r = (V b).regs.read r := fun b r h1 h2 h3 h4 h5 h6 => by
    rw [r6 b, r5 b, r4 b, r3 b, rwn _ _ h3, r2 b, rwn _ _ (fun e => by subst e; simp at h1), r1 b,
      d1 b r h1 h2 h4 h5 h6]
  have hkp : ∀ b a, ¬ InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24 a →
      (V6 b).mem.read8 a = (V' b).mem.read8 a := fun b a hd => by
    rw [hm6 b, kw64 t16 _ _ (fun h => hd (hc16 a h)), kw64 t0 _ _ (fun h => hd (hc0 a h))]
  have hk : ∀ b, KX p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs))
      (InRange (ia + BitVec.ofNat 64 (24 * ibs.length)) 24) (V6 b).mem (V b).mem := fun b a ha hd => by
    rw [hkp b a hd]; exact (hf b).2.2.2.1 a ha hd
  -- the new blocks are not in `ia`'s range
  have hnb : ∀ b (e : BitVec 64 × Nat), e ∈ ((u, ios[ibs.length]) :: if ip then [] else [(o, ios[ibs.length])]) →
      ∀ a, InRange (Q850.Seal.blk e.1 e.2).1 (Q850.Seal.blk e.1 e.2).2 a →
        (V6 b).mem.read8 a = (V' b).mem.read8 a := fun b e he a ha => by
    have hr := lr_of_vr (hV'.r b)
    rw [hsplit] at hr
    exact hkp b a fun hd => ldisj hz hr (hiaL b a (hc24 a hd)) ⟨_, blk_mem_oBlks he, ha⟩
  have hblkb : ∀ (b : Bool) (e : BitVec 64 × Nat), e ∈ ((u, ios[ibs.length]) :: if ip then [] else [(o, ios[ibs.length])]) →
      (Q850.Seal.blk e.1 e.2).1.toNat + (Q850.Seal.blk e.1 e.2).2 ≤ 2 ^ 48 := fun b e he => by
    have hr := lr_of_vr (hV'.r b)
    rw [hsplit] at hr
    exact (vblk_bnd hz hr (List.mem_append_right _ (blk_mem_oBlks he))).1
  have hnew : ∀ b, readLe (V6 b).mem (u - 8#64) 8 = max ios[ibs.length] 1 ∧
      readBytes (V6 b).mem u ios[ibs.length] =
        Q850.Seal.seg p (s b) (vs.getD 1 0 + ads.sum + (ios.take ibs.length).sum) ios[ibs.length] := fun b => by
    have hc := bf_congr (hblkb b (u, ios[ibs.length]) (List.mem_cons_self ..))
      (hnb b (u, ios[ibs.length]) (List.mem_cons_self ..))
    rw [hc.1, hc.2]; exact ⟨(hf b).2.2.2.2.1, (hf b).2.2.2.2.2.1⟩
  have hout : ip = false → ∀ b, readLe (V6 b).mem (o - 8#64) 8 = max ios[ibs.length] 1 := fun hip b => by
    have he : (o, ios[ibs.length]) ∈ ((u, ios[ibs.length]) :: if ip then [] else [(o, ios[ibs.length])]) := by
      simp [hip]
    have hc := bf_congr (hblkb b _ he) (hnb b _ he)
    rw [hc.1]; exact (hf b).2.2.2.2.2.2.1 hip
  have ap016 : Apart (ia + BitVec.ofNat 64 (24 * ibs.length)) 8 (ia + BitVec.ofNat 64 (24 * ibs.length + 16)) 8 :=
    fun q hq => off_nir t16 (by rw [ir_off (by omega), tn_add2 (by omega)]; omega)
  have ap816 : Apart (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) 8 (ia + BitVec.ofNat 64 (24 * ibs.length + 16)) 8 :=
    fun q hq => off_nir t16 (by rw [ir_off (by omega), tn_add2 (by omega)]; omega)
  have ap80 : Apart (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) 8 (ia + BitVec.ofNat 64 (24 * ibs.length)) 8 :=
    fun q hq => off_nir t0 (by rw [ir_off (by omega), tn_add2 (by omega)]; omega)
  have hcell : ∀ b, (V6 b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length)) = o ∧
      (V6 b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 8)) = u ∧
      (V6 b).mem.read64 (ia + BitVec.ofNat 64 (24 * ibs.length + 16)) = BitVec.ofNat 64 ios[ibs.length] :=
    fun b => by
      refine ⟨?_, ?_, ?_⟩
      · rw [hm6 b, read64_write64_apart _ _ _ _ ap016, read64_write64_same]
      · rw [hm6 b, read64_write64_apart _ _ _ _ ap816, read64_write64_apart _ _ _ _ ap80]
        exact (hf b).2.2.2.2.2.2.2
      · rw [hm6 b, read64_write64_same]
  have hrg : ∀ b, (V6 b).regs.read 19#5 = (V b).regs.read 19#5 ∧ (V6 b).regs.read 20#5 = (V b).regs.read 20#5 ∧
      (V6 b).regs.read 24#5 = (V b).regs.read 24#5 ∧ (V6 b).regs.read 23#5 = (V b).regs.read 23#5 := fun b =>
    ⟨hreg b 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hreg b 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  by_cases hn : ibs.length + 1 = ios.length
  · rw [if_pos hn] at hV6
    exact hdone V6 (ih_snoc hz hA hlt hou hV6 hcr hrg hk hnew hout hcell hu ho) hn
  · rw [if_neg hn] at hV6
    refine hnext V6 (ih_snoc hz hA hlt hou hV6 hcr hrg hk hnew hout hcell hu ho) (fun b => ⟨?_, ?_, ?_⟩) (by omega)
    · rw [hreg b 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h22 b]
    · rw [r6 b, r5 b, r4 b, r3 b, rws]
    · rw [hreg b 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h28 b]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS25
/-!
# q850 Task B (vr_sec): the io phase's setup (`vi_setup`)

From the ads' end `0x1003224` (`AH … abs`, `|abs| = |ads|`): `ldur x23, [x29, #-48]` (`|ios|`),
`str x27, [sp, #48]` (`aa`), `x8 = 24 |ios|` (`add x8, x23, x23, lsl #1; lsl x8, x8, #3`), `max`, `OPENSSL_malloc`
(`ia`), `str x0, [sp, #72]`, `cbz x0` (not taken), `cbz x23` → `IH … [] []` at `0x10032ec` (no ios); otherwise
`ldur x22, [x29, #-40]` (`iol`), `mov x21, xzr`, `mov w28, #24`, `b` → `IH … [] []` at the loop head `0x1003274`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem mcIA : Q850.Seal.MalCode 0x223c 0x2ee4#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem mul3 (m : Nat) (h : m < 2 ^ 61) :
    BitVec.ofNat 64 m + shift64 (BitVec.ofNat 64 m) .LSL 1 = BitVec.ofNat 64 (3 * m) := by
  show BitVec.ofNat 64 m + BitVec.ofNat 64 m <<< 1 = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega)]
  omega

/-- **`IH … [] []`** right after `ia`'s allocation and its frame store. -/
theorem ih_nil {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool} {nb aa ia pc : BitVec 64}
    {abs : List (BitVec 64)} {W0 V : Bool → State}
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (secU p (uA (vs.getD 1 0) nb aa ads abs)) pc
      (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk ia (24 * ios.length)]) p.O p.Q
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
        [Q850.Seal.blk ia (24 * ios.length)]))
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
        [Q850.Seal.blk ia (24 * ios.length)]))
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++
        [Q850.Seal.blk ia (24 * ios.length)]))
      (vs.getD 1 0 + ads.sum) V)
    (hcr : CR p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs) ++ [Q850.Seal.blk ia (24 * ios.length)])
      (vRI kind vs ios ip 0))
    (hrg : ∀ b, (V b).regs.read 19#5 = (W0 b).regs.read 19#5 ∧ (V b).regs.read 20#5 = (W0 b).regs.read 20#5 ∧
      (V b).regs.read 24#5 = (W0 b).regs.read 24#5)
    (h23 : ∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 ios.length)
    (hm : ∀ b, (V b).mem = (W0 b).mem)
    (hub : ∀ e ∈ uA (vs.getD 1 0) nb aa ads abs,
      8 ≤ e.1.toNat ∧ e.1.toNat + e.2 ≤ 2 ^ 48 ∧ (e.1 - 8#64).toNat = e.1.toNat - 8)
    (hia : 8 ≤ ia.toNat ∧ ia.toNat + 24 * ios.length ≤ 2 ^ 48 ∧ (ia - 8#64).toNat = ia.toNat - 8) :
    IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs [] [] pc W0 V := by
  have eU : uSec (vs.getD 1 0) ads ios ip nb aa ia abs [] [] =
      uA (vs.getD 1 0) nb aa ads abs ++ [(ia, 24 * ios.length)] := by rw [uSec_eq]; simp [uIO]
  have eL := la_snoc (lsts adl iol ads ios) (uA (vs.getD 1 0) nb aa ads abs) ia (24 * ios.length)
  refine ⟨by simp, rfl, fun _ => rfl, ?_, ?_, fun b => (hrg b).1, fun b => (hrg b).2.1, fun b => (hrg b).2.2, h23,
    fun b a _ _ => by rw [hm b], ?_, fun b e h => absurd h (by simp), fun _ b e h => absurd h (by simp),
    fun b e h => absurd h (by simp)⟩
  · rw [eU, eL]
    simp only [List.length_nil, List.take_zero, List.sum_nil, Nat.add_zero]
    exact vat_smono hV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha =>
      ha.elim Or.inl fun ⟨e, he, hea⟩ => Or.inr ⟨e, List.mem_append_left _ he, hea⟩⟩
  · rw [eU, eL]; exact hcr
  · rw [eU]
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hub e he
    · rw [List.mem_singleton] at he; subst he; exact hia

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS26
/-!
# q850 Task B (vr_sec): the io phase's setup (`vi_setup`)

From `AH … abs` at `0x1003224` (`|abs| = |ads|`) to `IH … [] []` at `0x10032ec` (no ios) or at the loop
head `0x1003274`; the continuation also learns the pair `W0` after `ia`'s allocation and frame store.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The io phase's setup**. -/
theorem vi_setup (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W : Bool → State}
    (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    {nb aa : BitVec 64} {abs : List (BitVec 64)} {U VA : Bool → State}
    (hA : AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x1003224#64 U VA) (hl : abs.length = ads.length)
    (hUF : UF p s kind vs ads (lsts adl iol ads ios) nb aa W U)
    (h : ∀ (ia : BitVec 64) (W0 V : Bool → State) (pc : BitVec 64),
      IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs [] [] pc W0 V →
      WF p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) aa ia ios.length VA W0 →
      (ios = [] ∧ pc = 0x10032ec#64 ∨ ios ≠ [] ∧ pc = 0x1003274#64 ∧
        ∀ b, (V b).regs.read 22#5 = iol ∧ (V b).regs.read 21#5 = BitVec.ofNat 64 0 ∧
          (V b).regs.read 28#5 = BitVec.ofNat 64 24) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) VA (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hn48 := nios_bnd hz (lr_of_vr (hA.va.r false))
  have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hfrA : ∀ b a, VFr p a → (VA b).mem.read8 a = (U b).mem.read8 a := fun b a ha =>
    hA.kx b a (Or.inr ha) fun h' => vfr_nblk hz (lr_of_vr (hA.va.r b)) ha
      (inLive_app_r (ur_in hz (lr_of_vr (hA.va.r b)) hmA h'))
  have hvk : ∀ b cc, 0x60 ≤ cc → cc + 8 ≤ 0x80 →
      (VA b).mem.read64 (vq p + BitVec.ofNat 64 cc) = (W b).mem.read64 (vq p + BitVec.ofNat 64 cc) :=
    fun b cc h1 h2 => (read64_congr (P := VFr p) (hfrA b) _ fun i hi =>
      ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩).trans
      (vk_rd64 (hUF b).2.2.2.2.2.2.2 cc (Or.inr (Or.inr ⟨h1, h2⟩)))
  have hc : (ads.take abs.length).sum = ads.sum := by rw [hl, List.take_length]
  have hV0 := vat_pc hA.va (show (0x1003224#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2224) by decide)
  rw [hc] at hV0
  have hS : ∀ a, DrvScratch p a → (secU p (uA (vs.getD 1 0) nb aa ads abs)).mem a := fun a ha => Or.inl (Or.inr ha)
  -- ldur x23, [x29, #-48]
  refine vL hz htl 0x2224 .W64 .X64 23#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64)
    (vq p + BitVec.ofNat 64 0x60) (BitVec.ofNat 64 ios.length) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2224 (by decide) (by decide)) rfl (by decide) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV0.x29 b) b 0x60 _ (by decide))
    (fun b => canRead_rw (vfrw hz hV0 b 0x60 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [hvk b 0x60 (by omega) (by omega)]; exact hW.vl.m60 b)
    fun V1 hV1 r1 m1 => ?_
  -- str x27, [sp, #48]
  refine vSf hz hS htl 0x2228 (.gpr 27#5) (.Offset .sp 0x30#64) 0x30 (fun _ => aa) rfl (by decide)
    (by decide) (Q850.Seal.nl_29 0x2228 (by decide) (by decide)) (by decide) (by decide) hV1
    (fun b => vspal hz (fun b => (hV1.r b).sp) b _) (fun b => vspea (fun b => (hV1.r b).sp) b 0x30)
    (fun b => by rw [rd64r _ _ rfl, r1 b, rwn _ _ (by decide), hA.x27 b]) fun V2 hV2 r2 m2 => ?_
  -- add x8, x23, x23, lsl #1
  refine vR hz htl 0x222c (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 23#5) (.gpr 23#5) .LSL 1)
    (fun b => (V2 b).regs.write 8#5 (BitVec.ofNat 64 (3 * ios.length)))
    (BitVec.ofNat 64 (0x1001000 + (0x222c + 4))) (fun b => (V2 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x222c (by decide) (by decide)) hV2
    (fun b => by
      have hx : (V2 b).regs.read 23#5 = BitVec.ofNat 64 ios.length := by rw [r2 b, r1 b, rws]
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl, hx, mul3 _ (by omega), hV2.pc b, pc4])
    (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 8#5 _)
    (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 _ => ?_
  -- lsl x8, x8, #3
  refine vR hz htl 0x2230 (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 8#5) 61 60)
    (fun b => (V3 b).regs.write 8#5 (BitVec.ofNat 64 (24 * ios.length)))
    (BitVec.ofNat 64 (0x1001000 + (0x2230 + 4))) (fun b => (V3 b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2230 (by decide) (by decide)) hV3
    (fun b => by
      have hx : (V3 b).regs.read 8#5 = BitVec.ofNat 64 (3 * ios.length) := by rw [r3 b, rws]
      rw [exec_lsl3 _ _ _ rfl rfl, hx, shl3 _ (by omega), show 8 * (3 * ios.length) = 24 * ios.length by omega,
        hV3.pc b, pc4])
    (pubR (R := fun b => (V3 b).regs) (fun i hi => hV3.xi.low.1 i hi) 8#5 _)
    (fun hf => hV3.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V4 hV4 r4 m4 _ => ?_
  -- cmp x8, #1
  refine vR hz htl 0x2234 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false) (fun b => (V4 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2234 + 4)))
    (fun _ => cmp64 (BitVec.ofNat 64 (24 * ios.length)) ((1#12 : BitVec 12).zeroExtend 64)) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2234 (by decide) (by decide)) hV4
    (fun b => by
      have hx : (V4 b).regs.read 8#5 = BitVec.ofNat 64 (24 * ios.length) := by rw [r4 b, rws]
      rw [exec_cmpi _ _ _ rfl, hx, hV4.pc b, pc4])
    (fun i hi => hV4.xi.low.1 i hi) (fun _ => rfl) (fun _ => rfl) fun V5 hV5 r5 m5 p5 => ?_
  -- csinc x0, x8, xzr, hi
  refine vR hz htl 0x2238 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI)
    (fun b => (V5 b).regs.write 0#5 (BitVec.ofNat 64 (max (24 * ios.length) 1)))
    (BitVec.ofNat 64 (0x1001000 + (0x2238 + 4))) (fun b => (V5 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2238 (by decide) (by decide)) hV5
    (fun b => by
      have hx : (V5 b).regs.read 8#5 = BitVec.ofNat 64 (24 * ios.length) := by rw [r5 b, r4 b, rws]
      rw [exec_csincz _ _ _ _ rfl rfl, p5 b, hx, Q850.Seal.csinc_max _ (by omega), hV5.pc b, pc4])
    (pubR (R := fun b => (V5 b).regs) (fun i hi => hV5.xi.low.1 i hi) 0#5 _)
    (fun hf => hV5.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)]) fun V6 hV6 r6 m6 _ => ?_
  -- bl OPENSSL_malloc
  have hcr : CR p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs))
      (oReq (24 * ios.length) :: vRI kind vs ios ip 0) := by
    have := hA.cr
    rw [hl, List.drop_length, List.map_nil, List.nil_append] at this
    simpa [vRB, vRI] using this
  obtain ⟨-, cP, cC, cB, cR⟩ := cr_pop hcr 0#64
  refine vat_mal hz (M := fun a => ∃ e ∈ uA (vs.getD 1 0) nb aa ads abs, InRange e.1 e.2 a)
    (fun a h => secU_live hz (lr_of_vr (hV6.r false)) h) htl mcIA hV6
    (fun b => by rw [r6 b, rws]) (by omega) ⟨cP, cC, cB, cR⟩ fun ia U' hU hUf hi8 hin hie => ?_
  have hcr2 := (cr_pop hcr ia).1
  obtain ⟨e1, e2, e3⟩ := cost3 (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) ia
    (24 * ios.length) p.b p.n p.t
  rw [e1, e2, e3] at hU
  have hi0 : ia ≠ 0#64 := fun e => by rw [e] at hi8; simp at hi8
  have hU0 : ∀ b, (U' b).regs.read 0#5 = ia := fun b => (hUf b).1
  -- str x0, [sp, #72]
  refine vSf hz hS htl 0x2240 (.gpr 0#5) (.Offset .sp 0x48#64) 0x48 (fun _ => ia) rfl (by decide)
    (by decide) (Q850.Seal.nl_29 0x2240 (by decide) (by decide)) (by decide) (by decide) hU
    (fun b => vspal hz (fun b => (hU.r b).sp) b _) (fun b => vspea (fun b => (hU.r b).sp) b 0x48)
    (fun b => by rw [rd64r _ _ rfl, hU0 b]) fun W0 hW0 rW mW => ?_
  -- the facts about `W0`
  have hWr : ∀ b (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 23#5 →
      (W0 b).regs.read r = (VA b).regs.read r := fun b r h1 h2 h3 => by
    rw [rW b, (hUf b).2.1 r h1 h2, r6 b, rwn _ _ (fun e => by subst e; simp at h1), r5 b, r4 b,
      rwn _ _ (fun e => by subst e; simp at h1), r3 b, rwn _ _ (fun e => by subst e; simp at h1), r2 b, r1 b,
      rwn _ _ h3]
  have hWF : WF p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) aa ia ios.length VA W0 := by
    intro b
    have hk : ∀ a, (InLive (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) a ∨ VFr p a) →
        ¬ FC p 0x30 a → ¬ FC p 0x48 a → (W0 b).mem.read8 a = (VA b).mem.read8 a := fun a ha h30 h48 => by
      rw [mW b, fc_keep h48, (hUf b).2.2.1 a ha, m6 b, m5 b, m4 b, m3 b, m2 b, fc_keep h30, m1 b]
    refine ⟨hk, ?_, by rw [mW b, read64_write64_same], ?_, hWr b 19#5 (by decide) (by decide) (by decide),
      hWr b 20#5 (by decide) (by decide) (by decide), hWr b 24#5 (by decide) (by decide) (by decide)⟩
    · rw [mW b, read64_write64_apart _ _ _ _ (vq_apn 0x30 0x48 8 8 (by decide) (by decide) (by decide)
        (by decide) (by decide)), read64_congr (P := VFr p) (fun a ha => (hUf b).2.2.1 a (Or.inr ha)) _
        fun i hi => ⟨0x30 + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩,
        m6 b, m5 b, m4 b, m3 b, m2 b, read64_write64_same]
    · rw [← (hUf b).2.2.2]
      have hbb := (vblk_bnd hz (lr_of_vr (hU.r b)) (List.mem_append_right _ (List.mem_singleton_self _))).1
      obtain ⟨-, pp2⟩ := Q850.Seal.blk_parts0 hbb
      refine readLe_congr fun q hq => ?_
      have hp1 := pp2 q hq
      have hno := ((lr_of_vr (hU.r b)).lx _ (List.mem_append_right _ (List.mem_singleton_self _)) _ hp1.1).2.1
      rw [mW b, fc_keep (blk_nfc hz (by decide) hno)]
  -- cbz x0 (not taken)
  refine vR hz htl 0x2244 (.cbz .W64 false (.gpr 0#5) 0xa0#64) (fun b => (W0 b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x2244 + 4))) (fun b => (W0 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2244 (by decide) (by decide)) hW0
    (fun b => by
      have hx : (W0 b).regs.read 0#5 = ia := by rw [rW b, hU0 b]
      rw [exec_cbz64 _ _ _ rfl, hx, if_neg hi0, hW0.pc b, pc4])
    (fun i hi => hW0.xi.low.1 i hi) (fun hf => hW0.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V8 hV8 r8 m8 _ => ?_
  -- cbz x23, 0x10032ec
  have hx23 : ∀ b, (V8 b).regs.read 23#5 = BitVec.ofNat 64 ios.length := fun b => by
    rw [r8 b, rW b, (hUf b).2.1 23#5 (by decide) (by decide), r6 b, rwn _ _ (by decide), r5 b, r4 b,
      rwn _ _ (by decide), r3 b, rwn _ _ (by decide), r2 b, r1 b, rws]
  have ep1 : BitVec.ofNat 64 (0x1001000 + (0x2244 + 4)) + 0xa4#64 = 0x10032ec#64 := by decide
  have ep2 : BitVec.ofNat 64 (0x1001000 + (0x2244 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + (0x2248 + 4)) := by
    decide
  refine vR hz htl 0x2248 (.cbz .W64 false (.gpr 23#5) 0xa4#64) (fun b => (V8 b).regs)
    (if ios.length = 0 then 0x10032ec#64 else BitVec.ofNat 64 (0x1001000 + (0x2248 + 4)))
    (fun b => (V8 b).pstate) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2248 (by decide) (by decide)) hV8
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, hx23 b, hV8.pc b]
      by_cases hn : ios.length = 0
      · rw [if_pos (by rw [hn]), if_pos hn, ep1]
      · rw [if_neg (fun e => hn ((ofNat_eq_iff (by omega) (by omega)).1 e)), if_neg hn, ep2])
    (fun i hi => hV8.xi.low.1 i hi) (fun hf => hV8.xi.low.2.2.2.1 hf) (fun _ => rfl)
    fun V9 hV9 r9 m9 _ => ?_
  have hrg9 : ∀ b, (V9 b).regs.read 19#5 = (W0 b).regs.read 19#5 ∧ (V9 b).regs.read 20#5 = (W0 b).regs.read 20#5 ∧
      (V9 b).regs.read 24#5 = (W0 b).regs.read 24#5 := fun b => by
    rw [r9 b, r8 b]; exact ⟨rfl, rfl, rfl⟩
  have hm9 : ∀ b, (V9 b).mem = (W0 b).mem := fun b => by rw [m9 b, m8 b]
  by_cases hn : ios.length = 0
  · rw [if_pos hn] at hV9
    exact h ia W0 V9 _ (ih_nil hV9 hcr2 hrg9 (fun b => by rw [r9 b, hx23 b]) hm9 hA.ub ⟨hi8, hin, hie⟩) hWF
      (Or.inl ⟨List.length_eq_zero_iff.1 hn, rfl⟩)
  · rw [if_neg hn] at hV9
    -- ldur x22, [x29, #-40]
    have hk1 : ∀ b, (V9 b).mem.read64 (vq p + BitVec.ofNat 64 0x68) = iol := fun b => by
      rw [hm9 b, read64_congr (P := fun a => VFr p a ∧ ¬ FC p 0x30 a ∧ ¬ FC p 0x48 a)
        (fun a ⟨h1, h2, h3⟩ => (hWF b).1 a (Or.inr h1) h2 h3) _ fun i hi =>
          ⟨⟨0x68 + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩, ?_, ?_⟩,
        hvk b 0x68 (by omega) (by omega)]
      · exact hW.vl.m68 b
      · rintro ⟨q, hq, e⟩
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
        have := vq_inj (by omega) (by omega) e; omega
      · rintro ⟨q, hq, e⟩
        rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at e
        have := vq_inj (by omega) (by omega) e; omega
    refine vL hz htl 0x224c .W64 .X64 22#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64)
      (vq p + BitVec.ofNat 64 0x68) iol rfl (by decide) (by decide)
      (Q850.Seal.nl_29 0x224c (by decide) (by decide)) rfl (by decide) hV9
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => vfpea (fun b => hV9.x29 b) b 0x68 _ (by decide))
      (fun b => canRead_rw (vfrw hz hV9 b 0x68 (by decide)))
      (fun b => by simp only [ldVal, Mem.readSized]; exact hk1 b)
      fun V10 hV10 r10 m10 => ?_
    -- mov x21, xzr
    refine vR hz htl 0x2250 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr .xzr .LSL 0)
      (fun b => (V10 b).regs.write 21#5 0#64) (BitVec.ofNat 64 (0x1001000 + (0x2250 + 4)))
      (fun b => (V10 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2250 (by decide) (by decide)) hV10
      (fun b => by rw [exec_movxz _ _ rfl, hV10.pc b, pc4])
      (pubR (R := fun b => (V10 b).regs) (fun i hi => hV10.xi.low.1 i hi) 21#5 _)
      (fun hf => hV10.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
      fun V11 hV11 r11 m11 _ => ?_
    -- mov w28, #24
    refine vR hz htl 0x2254 (.moveWide .W32 .MOVZ (.gpr 28#5) 0x18#16 0)
      (fun b => (V11 b).regs.write 28#5 (BitVec.ofNat 64 24)) (BitVec.ofNat 64 (0x1001000 + (0x2254 + 4)))
      (fun b => (V11 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2254 (by decide) (by decide)) hV11
      (fun b => by rw [exec_movz32 _ _ _ rfl, hV11.pc b, pc4]; rfl)
      (pubR (R := fun b => (V11 b).regs) (fun i hi => hV11.xi.low.1 i hi) 28#5 _)
      (fun hf => hV11.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
      fun V12 hV12 r12 m12 _ => ?_
    -- b 0x1003274
    refine vR hz htl 0x2258 (.b 0x1c#64) (fun b => (V12 b).regs) 0x1003274#64 (fun b => (V12 b).pstate) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2258 (by decide) (by decide)) hV12
      (fun b => by
        rw [Q786.exec_b, hV12.pc b,
          show BitVec.ofNat 64 (0x1001000 + (0x2254 + 4)) + 0x1c#64 = 0x1003274#64 by decide])
      (fun i hi => hV12.xi.low.1 i hi) (fun hf => hV12.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V13 hV13 r13 m13 _ => ?_
    refine h ia W0 V13 _ (ih_nil hV13 hcr2 (fun b => ?_) (fun b => ?_)
      (fun b => by rw [m13 b, m12 b, m11 b, m10 b, hm9 b]) hA.ub ⟨hi8, hin, hie⟩) hWF
      (Or.inr ⟨fun e => hn (by rw [e]; rfl), rfl, fun b => ⟨?_, ?_, ?_⟩⟩)
    · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, rwn _ _ (by decide), r10 b, rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hrg9 b
    · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, rwn _ _ (by decide), r10 b, rwn _ _ (by decide), r9 b]
      exact hx23 b
    · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, rwn _ _ (by decide), r10 b, rws]
    · rw [r13 b, r12 b, rwn _ _ (by decide), r11 b, rws]
    · rw [r13 b, r12 b, rws]

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS27
/-!
# q850 Task B (vr_sec): the io loop (`vi_loop`) and the whole secret phase up to `IH` (`vs_all`)

* `vi_loop`: from `IH … ibs obs` at the loop head (`|ibs| < |ios|`, `x22 = iol`, `x21 = |ibs|`, `x28 = 24`), by
  induction on `|ios| - |ibs|`, to `IH … ibs' obs'` at `0x10032ec` with `|ibs'| = |ios|`.
* `vs_all`: from `VT` to `IH` at `0x10032ec` with all entries, with every intermediate fact (`UF`, `AH`, `WF`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The io loop**. -/
theorem vi_loop (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) {nb aa ia : BitVec 64} {abs : List (BitVec 64)}
    {W0 : Bool → State}
    (hW48 : ∀ b, (W0 b).mem.read64 (vq p + BitVec.ofNat 64 0x48) = ia)
    (hW54 : ∀ b, (W0 b).mem.read32 (vq p + BitVec.ofNat 64 0x54) = if ip then 0#32 else 1#32)
    (harr0 : ∀ b, LArr (W0 b).mem iol ios)
    (hdone : ∀ ibs obs V', IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x10032ec#64 W0 V' →
      ibs.length = ios.length → TReach k (fun b => TokStop (s b)) V' (Q810D.TokGoalX H E C env p s)) :
    ∀ (m : Nat) (ibs obs : List (BitVec 64)) (V : Bool → State), ios.length - ibs.length = m →
      ibs.length < ios.length →
      IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x1003274#64 W0 V →
      (∀ b, (V b).regs.read 22#5 = iol ∧ (V b).regs.read 21#5 = BitVec.ofNat 64 ibs.length ∧
        (V b).regs.read 28#5 = BitVec.ofNat 64 24) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  intro m
  induction m with
  | zero => intro ibs obs V hm hlt; omega
  | succ m ih =>
    intro ibs obs V hm hlt hA hr
    have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
    have hkl : ∀ b a, InLive (lsts adl iol ads ios) a → (V b).mem.read8 a = (W0 b).mem.read8 a := fun b a ha =>
      hA.kx b a (Or.inl (inLive_app_l ha)) fun h' =>
        ldisj hz (lr_of_vr (hA.va.r b)) ha (ur_in hz (lr_of_vr (hA.va.r b)) hmI h')
    have hrd : ∀ b, (V b).mem.read64 (iol + BitVec.ofNat 64 (8 * ibs.length)) = BitVec.ofNat 64 ios[ibs.length] ∧
        RwN (V b).mem (iol + BitVec.ofNat 64 (8 * ibs.length)) 8 := fun b =>
      ih_arr hz (lr_of_vr (hA.va.r b)) hlt (hkl b) (harr0 b)
    have h22 := fun b => (hr b).1
    have h21 := fun b => (hr b).2.1
    have h28 := fun b => (hr b).2.2
    refine vi_head hz hp hA hlt h22 h21 hrd fun u V8 hV8 hcr hD hu8 hun hue => ?_
    refine vi_mid hz hp hA hlt h22 h21 h28 hW48 hW54 harr0 hV8 hcr hD ⟨hu8, hun, hue⟩
      fun o V' hou hV' hcr' hf ho => ?_
    refine vi_tail hz hA hlt h22 h21 h28 harr0 hou hV' hcr' hf ⟨hu8, hun, hue⟩ ho
      (fun V'' hA' hr' hlt' => ?_) (fun V'' hA' hn => hdone _ _ V'' hA' (by simp; omega))
    exact ih (ibs ++ [u]) (obs ++ [o]) V'' (by simp; omega) (by simp; omega) hA'
      (fun b => ⟨(hr' b).1, by rw [List.length_append, List.length_singleton]; exact (hr' b).2.1, (hr' b).2.2⟩)

/-- **The secret phase up to the io array's end**, from `VT`. -/
theorem vs_all (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W : Bool → State}
    (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ (nb aa ia : BitVec 64) (abs ibs obs : List (BitVec 64)) (U VA W0 V : Bool → State),
      IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x10032ec#64 W0 V →
      abs.length = ads.length → ibs.length = ios.length →
      UF p s kind vs ads (lsts adl iol ads ios) nb aa W U →
      AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x1003224#64 U VA →
      WF p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) aa ia ios.length VA W0 →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  refine vs_ads hz hW hp fun nb aa abs U VA hA hl hUF => ?_
  refine vi_setup hz hW hA hl hUF fun ia W0 V pc hI hWF hc => ?_
  rcases hc with ⟨h0, rfl⟩ | ⟨hne, rfl, hr⟩
  · exact h nb aa ia abs [] [] U VA W0 V hI hl (by simp [h0]) hUF hA hWF
  have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hfrA : ∀ b a, VFr p a → (VA b).mem.read8 a = (U b).mem.read8 a := fun b a ha =>
    hA.kx b a (Or.inr ha) fun h' => vfr_nblk hz (lr_of_vr (hA.va.r b)) ha
      (inLive_app_r (ur_in hz (lr_of_vr (hA.va.r b)) hmA h'))
  have nfc : ∀ cc c, c < 2 ^ 32 → cc < 2 ^ 31 → (c < cc ∨ cc + 8 ≤ c) → ¬ FC p cc (vq p + BitVec.ofNat 64 c) :=
    fun cc c h1 h2 h3 ⟨q, hq, e⟩ => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
      have := vq_inj (by omega) (by omega) e; omega
  have hk54 : ∀ b a, (∃ c, 0x54 ≤ c ∧ c < 0x58 ∧ a = vq p + BitVec.ofNat 64 c) →
      (W0 b).mem.read8 a = (W b).mem.read8 a := fun b a ⟨c, h1, h2, ha⟩ => by
    subst ha
    have hfr : VFr p (vq p + BitVec.ofNat 64 c) := ⟨c, Or.inl (by omega), rfl⟩
    rw [(hWF b).1 _ (Or.inr hfr) (nfc 0x30 c (by omega) (by omega) (by omega))
      (nfc 0x48 c (by omega) (by omega) (by omega)), hfrA b _ hfr,
      (hUF b).2.2.2.2.2.2.2 _ (Or.inr ⟨c, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)), rfl⟩)]
  have hW54 : ∀ b, (W0 b).mem.read32 (vq p + BitVec.ofNat 64 0x54) = if ip then 0#32 else 1#32 := fun b => by
    rw [read32_congr (hk54 b) _ fun i hi => ⟨0x54 + i, by omega, by omega,
      by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩]
    exact hW.ipm b
  have hkl0 : ∀ b a, InLive (lsts adl iol ads ios) a → (W0 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => by
    have hr' := lr_of_vr (hA.va.r b)
    have nf : ∀ cc, cc < 0xe8 → ¬ FC p cc a := fun cc hcc ⟨q, hq, e⟩ =>
      vfr_nblk hz hr' ⟨cc + q, Or.inl (by omega), by rw [e, BitVec.add_assoc, BitVec.ofNat_add]⟩
        (inLive_app_l ha)
    rw [(hWF b).1 a (Or.inl (inLive_app_l ha)) (nf 0x30 (by omega)) (nf 0x48 (by omega)),
      hA.kx b a (Or.inl (inLive_app_l ha)) (fun h' => ldisj hz hr' ha (ur_in hz hr' hmA h')),
      (hUF b).2.2.2.2.2.2.2 a (Or.inl ha)]
  have harr0 : ∀ b, LArr (W0 b).mem iol ios := fun b i hi =>
    (ih_arr hz (lr_of_vr (hI.va.r b)) hi (hkl0 b) (hW.vl.arrI b)).1
  exact vi_loop hz hp (fun b => (hWF b).2.2.1) hW54 harr0
    (fun ibs obs V' hI' hl' => h nb aa ia abs ibs obs U VA W0 V' hI' hl hl' hUF hA hWF) _ [] [] V rfl
    (by simp; exact List.length_pos_iff.2 hne) hI
    (fun b => ⟨(hr b).1, by rw [List.length_nil]; exact (hr b).2.1, (hr b).2.2⟩)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS28
/-!
# q850 Task B (vr_sec): the keep facts at the secret phase's end

Byte keeps from the pair `V` at `0x10032ec` (`IH` with every entry) back to the earlier pairs `W0` (after
`ia`'s allocation), `VA` (after the ads), `U` (after `aa`'s allocation) and `W` (`VT`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem nfc_of (cc c : Nat) (h1 : c < 2 ^ 32) (h2 : cc < 2 ^ 31) (h3 : c < cc ∨ cc + 8 ≤ c) :
    ¬ FC p cc (vq p + BitVec.ofNat 64 c) := fun ⟨q, hq, e⟩ => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
  have := vq_inj (by omega) (by omega) e; omega

theorem blkOk_of {w : State} {u : BitVec 64} {n : Nat} {bs : Bytes}
    (hp : readLe w.mem (u - 8#64) 8 = max n 1) (hb : readBytes w.mem u n = bs) : Q850.Seal.BlkOk w u n bs := by
  have hl : bs.length = n := by rw [← hb, Q850.Seal.readBytes_len]
  exact ⟨hp, by rw [hl]; exact hb⟩

theorem offs_get : ∀ (ns : List Nat) (off i : Nat), i < ns.length →
    (offs off ns)[i]?.getD 0 = off + (ns.take i).sum
  | [], _, _, h => absurd h (by simp)
  | n :: ns, off, 0, _ => by simp [offs]
  | n :: ns, off, i + 1, h => by
    simp only [offs, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [offs_get ns (off + n) i (by simp at h; omega)]; omega

theorem eLxI (adl iol : BitVec 64) (ads ios : List Nat) (nl : Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) :
    lsts adl iol ads ios ++ oBlks (uSec nl ads ios ip nb aa ia abs ibs obs) =
      (lsts adl iol ads ios ++ oBlks (uA nl nb aa ads abs)) ++
        oBlks ((ia, 24 * ios.length) :: uIO ip ibs obs ios) := by
  rw [uSec_eq]; simp [oBlks]

theorem eLxA (adl iol : BitVec 64) (ads ios : List Nat) (nl : Nat) (nb aa : BitVec 64) (abs : List (BitVec 64)) :
    lsts adl iol ads ios ++ oBlks (uA nl nb aa ads abs) =
      (lsts adl iol ads ios ++ oBlks [(nb, nl)]) ++ oBlks ((aa, 16 * ads.length) :: abs.zip ads) := by
  simp [uA, oBlks]

/-- **The keeps at the secret phase's end**, for one run `b`. -/
theorem vsec_keep (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {W U VA W0 V : Bool → State} {pc pcA : BitVec 64}
    (hI : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs pc W0 V)
    (hUF : UF p s kind vs ads (lsts adl iol ads ios) nb aa W U)
    (hA : AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs pcA U VA)
    (hWF : WF p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) aa ia ios.length VA W0) (b : Bool) :
    -- blocks of `uA`: `V` = `VA`
    (∀ e ∈ uA (vs.getD 1 0) nb aa ads abs, ∀ a, InRange (Q850.Seal.blk e.1 e.2).1 (Q850.Seal.blk e.1 e.2).2 a →
      (V b).mem.read8 a = (VA b).mem.read8 a) ∧
    -- the nonce block: `V` = `U`
    (∀ a, InRange (Q850.Seal.blk nb (vs.getD 1 0)).1 (Q850.Seal.blk nb (vs.getD 1 0)).2 a →
      (V b).mem.read8 a = (U b).mem.read8 a) ∧
    -- `aa`'s prefix: `V` = `U`
    (∀ q, q < 8 → (V b).mem.read8 (aa - 8#64 + BitVec.ofNat 64 q) = (U b).mem.read8 (aa - 8#64 + BitVec.ofNat 64 q)) ∧
    -- `ia`'s prefix and the frame: `V` = `W0`
    (∀ q, q < 8 → (V b).mem.read8 (ia - 8#64 + BitVec.ofNat 64 q) = (W0 b).mem.read8 (ia - 8#64 + BitVec.ofNat 64 q)) ∧
    (∀ a, VFr p a → (V b).mem.read8 a = (W0 b).mem.read8 a) ∧
    -- the frame off `[0x30]`, `[0x48]`: `V` = `U`
    (∀ c, c < 0xf0 → (c < 0x30 ∨ 0x38 ≤ c) → (c < 0x48 ∨ 0x50 ≤ c) →
      (V b).mem.read8 (vq p + BitVec.ofNat 64 c) = (U b).mem.read8 (vq p + BitVec.ofNat 64 c)) ∧
    -- `VK`'s frame cells and the lists: `V` = `W`
    (∀ a, (∃ c, VKc c ∧ a = vq p + BitVec.ofNat 64 c) → (V b).mem.read8 a = (W b).mem.read8 a) ∧
    (∀ a, InLive (lsts adl iol ads ios) a → (V b).mem.read8 a = (W b).mem.read8 a) := by
  have hr := lr_of_vr (hI.va.r b)
  have hrA := lr_of_vr (hA.va.r b)
  have hr' := hr
  rw [eLxI] at hr'
  have hrA' := hrA
  rw [eLxA] at hrA'
  have hmI : (ia, 24 * ios.length) ∈ uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs := by simp [uSec]
  have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hmN : (nb, vs.getD 1 0) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hnI : ∀ a, (InLive (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) a ∨ VFr p a) →
      ¬ InRange ia (24 * ios.length) a := fun a ha h' => by
    rcases ha with ha | ha
    · exact ldisj hz hr' ha (ur_in hz hr' (List.mem_cons_self ..) h')
    · exact vfr_nblk hz hr ha (ur_live hz hr hmI h')
  have hK1 : ∀ a, (InLive (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) a ∨ VFr p a) →
      ¬ FC p 0x30 a → ¬ FC p 0x48 a → (V b).mem.read8 a = (VA b).mem.read8 a := fun a ha h30 h48 =>
    (hI.kx b a (ha.imp (fun h => by rw [la_snoc]; exact inLive_app_l h) id) (hnI a ha)).trans
      ((hWF b).1 a ha h30 h48)
  have hVA : ∀ e ∈ uA (vs.getD 1 0) nb aa ads abs, ∀ a,
      InRange (Q850.Seal.blk e.1 e.2).1 (Q850.Seal.blk e.1 e.2).2 a → (V b).mem.read8 a = (VA b).mem.read8 a :=
    fun e he a ha => by
      have hm := List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks he)
      have hno := ((vblk_bnd hz hrA hm).2 a ha).1
      exact hK1 a (Or.inl ⟨_, hm, ha⟩) (blk_nfc hz (by decide) hno) (blk_nfc hz (by decide) hno)
  have hfrA : ∀ a, VFr p a → (VA b).mem.read8 a = (U b).mem.read8 a := fun a ha =>
    hA.kx b a (Or.inr ha) fun h' => vfr_nblk hz hrA ha (inLive_app_r (ur_in hz hrA hmA h'))
  have hfrU : ∀ c, c < 0xf0 → (c < 0x30 ∨ 0x38 ≤ c) → (c < 0x48 ∨ 0x50 ≤ c) →
      (V b).mem.read8 (vq p + BitVec.ofNat 64 c) = (U b).mem.read8 (vq p + BitVec.ofNat 64 c) :=
    fun c h1 h2 h3 => by
      have hfr : VFr p (vq p + BitVec.ofNat 64 c) := ⟨c, Or.inl h1, rfl⟩
      rw [hK1 _ (Or.inr hfr) (nfc_of 0x30 c (by omega) (by omega) h2) (nfc_of 0x48 c (by omega) (by omega) h3),
        hfrA _ hfr]
  have hbbA := (vblk_bnd hz hrA (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hmA))).1
  have hbbI := (vblk_bnd hz hr (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hmI))).1
  refine ⟨hVA, fun a ha => ?_, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_, hfrU,
    fun a ⟨c, hc, ha⟩ => ?_, fun a ha => ?_⟩
  · rw [hVA _ hmN a ha]
    refine hA.kx b a (Or.inl (inLive_app_r ⟨_, by simp [oBlks], ha⟩)) fun h' => ?_
    exact ldisj hz hrA' (inLive_app_r ⟨_, by simp [oBlks], ha⟩) (ur_in hz hrA' (List.mem_cons_self ..) h')
  · obtain ⟨-, pp2⟩ := Q850.Seal.blk_parts0 hbbA
    rw [hVA _ hmA _ (pp2 q hq).1]
    exact hA.kx b _ (Or.inl (inLive_app_r ⟨_, by simp [oBlks], (pp2 q hq).1⟩)) (pp2 q hq).2
  · obtain ⟨-, pp2⟩ := Q850.Seal.blk_parts0 hbbI
    refine hI.kx b _ (Or.inl ⟨_, ?_, (pp2 q hq).1⟩) (pp2 q hq).2
    exact List.mem_append_right _ (blk_mem_oBlks (List.mem_append_right _ (List.mem_singleton_self _)))
  · exact hI.kx b a (Or.inr ha) fun h' => vfr_nblk hz hr ha (ur_live hz hr hmI h')
  · subst ha
    unfold VKc at hc
    rw [hfrU c (by omega) (by omega) (by omega)]
    exact (hUF b).2.2.2.2.2.2.2 _ (Or.inr ⟨c, hc, rfl⟩)
  · have nf : ∀ cc, cc < 0xe8 → ¬ FC p cc a := fun cc hcc ⟨q, hq, e⟩ =>
      vfr_nblk hz hrA ⟨cc + q, Or.inl (by omega), by rw [e, BitVec.add_assoc, BitVec.ofNat_add]⟩
        (inLive_app_l ha)
    rw [hK1 a (Or.inl (inLive_app_l ha)) (nf 0x30 (by omega)) (nf 0x48 (by omega)),
      hA.kx b a (Or.inl (inLive_app_l ha)) (fun h' => ldisj hz hrA ha (ur_in hz hrA hmA h'))]
    exact (hUF b).2.2.2.2.2.2.2 a (Or.inl ha)

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecS29
/-!
# q850 Task B (vr_sec): `VSec` at the secret phase's end and **`vr_sec_pf`**
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem rd64_of {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a) (x : BitVec 64)
    (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) {v : BitVec 64} (hv : m.read64 x = v) : m'.read64 x = v :=
  (read64_congr h x hx).trans hv

/-- **`VSec`** from the secret phase's facts. -/
theorem vsec_of (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat} {adl iol : BitVec 64}
    {ip : Bool} {W : Bool → State} (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {U VA W0 V : Bool → State}
    (hI : IH H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs 0x10032ec#64 W0 V)
    (hl : abs.length = ads.length) (hl' : ibs.length = ios.length)
    (hUF : UF p s kind vs ads (lsts adl iol ads ios) nb aa W U)
    (hA : AH H E C env p s Y kind vs ads ios adl iol ip nb aa abs 0x1003224#64 U VA)
    (hWF : WF p (lsts adl iol ads ios ++ oBlks (uA (vs.getD 1 0) nb aa ads abs)) aa ia ios.length VA W0) :
    VSec H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs V := by
  have hva := hI.va
  rw [hl', List.take_length] at hva
  have hlo : obs.length = ios.length := hI.lo.trans hl'
  refine ⟨hva, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩
  rotate_left
  · -- VIn
    obtain ⟨kVA, kN, -, -, -, -, -, -⟩ := vsec_keep hz hI hUF hA hWF b
    have hr := lr_of_vr (hI.va.r b)
    have hrA := lr_of_vr (hA.va.r b)
    have hmN : (nb, vs.getD 1 0) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
    refine ⟨?_, fun i h h' => ?_, fun i h h' => ?_⟩
    · have hbb := (vblk_bnd hz hrA (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hmN))).1
      obtain ⟨e1, e2⟩ := bf_congr hbb kN
      exact blkOk_of (e1.trans (hUF b).2.2.2.2.1) (e2.trans (hUF b).2.2.2.2.2.1)
    · have hm : (abs[i], ads[i]) ∈ uA (vs.getD 1 0) nb aa ads abs :=
        List.mem_append_right _ (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
      have hbb := (vblk_bnd hz hrA (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hm))).1
      obtain ⟨e1, e2⟩ := bf_congr hbb (kVA _ hm)
      rw [offs_get ads _ i h]
      exact blkOk_of (e1.trans (hA.pa b i h' h).1) (e2.trans (hA.pa b i h' h).2)
    · rw [offs_get ios _ i h]
      exact blkOk_of (hI.pi b i h' h).1 (hI.pi b i h' h).2
  · exact (hI.x19 b).trans (((hWF b).2.2.2.2.1).trans ((hA.x19 b).trans (hUF b).1))
  · exact (hI.x24 b).trans (((hWF b).2.2.2.2.2.2).trans ((hA.x24 b).trans (hUF b).2.1))
  · exact (hI.x20 b).trans (((hWF b).2.2.2.2.2.1).trans (hA.x20 b))
  · exact hI.x23 b
  -- VLoc
  obtain ⟨kVA, kN, kAA, kIA, kF0, kFU, kFW, kL⟩ := vsec_keep hz hI hUF hA hWF b
  have hr := lr_of_vr (hI.va.r b)
  have hrA := lr_of_vr (hA.va.r b)
  have hmA : (aa, 16 * ads.length) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
  have hubA := hA.ub _ hmA
  simp only at hubA
  have fW : ∀ cc, VKc cc → VKc (cc + 7) → ∀ {v}, (W b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v →
      (V b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v := fun cc h1 h2 _ hv =>
    rd64_of kFW _ (fun i hi => ⟨cc + i, by unfold VKc at *; omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩) hv
  have fU : ∀ cc, cc + 8 ≤ 0xf0 → (cc + 8 ≤ 0x30 ∨ 0x38 ≤ cc) → (cc + 8 ≤ 0x48 ∨ 0x50 ≤ cc) →
      ∀ {v}, (U b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v → (V b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v :=
    fun cc h1 h2 h3 _ hv => rd64_of (P := fun a => ∃ c, c < 0xf0 ∧ (c < 0x30 ∨ 0x38 ≤ c) ∧ (c < 0x48 ∨ 0x50 ≤ c) ∧
        a = vq p + BitVec.ofNat 64 c) (fun a ⟨c, c1, c2, c3, ha⟩ => by subst ha; exact kFU c c1 c2 c3) _
      (fun i hi => ⟨cc + i, by omega, by omega, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩) hv
  have f0 : ∀ cc, cc + 8 ≤ 0xf0 → ∀ {v}, (W0 b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v →
      (V b).mem.read64 (vq p + BitVec.ofNat 64 cc) = v := fun cc h1 _ hv =>
    rd64_of (P := VFr p) kF0 _ (fun i hi => ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩) hv
  refine ⟨hl, hl', hlo, fun hip => hI.oi hip, fW 0x78 (by unfold VKc; omega) (by unfold VKc; omega) (hW.vl.m78 b),
    fW 0x70 (by unfold VKc; omega) (by unfold VKc; omega) (hW.vl.m70 b),
    fW 0x68 (by unfold VKc; omega) (by unfold VKc; omega) (hW.vl.m68 b),
    fW 0x60 (by unfold VKc; omega) (by unfold VKc; omega) (hW.vl.m60 b),
    fun i hi => (ah_arr hz hr hi kL (hW.vl.arrA b)).1, fun i hi => (ih_arr hz hr hi kL (hW.vl.arrI b)).1,
    fU 0x38 (by omega) (by omega) (by omega) (hUF b).2.2.1, f0 0x30 (by omega) (hWF b).2.1,
    f0 0x48 (by omega) (hWF b).2.2.1, fU 0x20 (by omega) (by omega) (by omega) (hUF b).2.2.2.1,
    fW 0x28 (by unfold VKc; omega) (by unfold VKc; omega) (hW.m28 b),
    fW 0x18 (by unfold VKc; omega) (by unfold VKc; omega) (hW.m18 b), ?_, fun i h => ?_,
    fun i h => hI.ie b i (by omega) (by omega) h, ?_⟩
  · rw [read32_congr kFW _ fun i hi => ⟨0x54 + i, by unfold VKc; omega,
      by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩]
    exact hW.ipm b
  · have hcell : ∀ q, q + 8 ≤ 16 * ads.length →
        (V b).mem.read64 (aa + BitVec.ofNat 64 q) = (VA b).mem.read64 (aa + BitVec.ofNat 64 q) := fun q hq =>
      read64_congr (P := InRange aa (16 * ads.length))
        (fun a ha => kVA _ hmA a ((Q850.Seal.blk_parts0 (vblk_bnd hz hrA
          (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hmA))).1).1 a ha)) _
        fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ir_self (by omega) (by omega)
    obtain ⟨a1, a2⟩ := hA.ae b i (by omega) h
    exact ⟨(hcell _ (by omega)).trans a1, (hcell _ (by omega)).trans a2⟩
  · intro e he
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at he
    rcases he with ((rfl | rfl | he) | rfl | he) | he | he
    · have hmN : (nb, vs.getD 1 0) ∈ uA (vs.getD 1 0) nb aa ads abs := by simp [uA]
      have hbb := (vblk_bnd hz hrA (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hmN))).1
      exact (bf_congr hbb kN).1.trans (hUF b).2.2.2.2.1
    · exact (readLe_congr fun q hq => kAA q hq).trans (hUF b).2.2.2.2.2.2.1
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      have hm : (abs.zip ads)[i] ∈ uA (vs.getD 1 0) nb aa ads abs := List.mem_append_right _ (List.getElem_mem _)
      have hbb := (vblk_bnd hz hrA (List.mem_append_right (lsts adl iol ads ios) (blk_mem_oBlks hm))).1
      rw [(bf_congr hbb (kVA _ hm)).1]
      simp only [List.getElem_zip]
      simp only [List.length_zip] at hi
      exact (hA.pa b i (by omega) (by omega)).1
    · exact (readLe_congr fun q hq => kIA q hq).trans (hWF b).2.2.2.1
    · simp at he
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_zip]
      simp only [List.length_zip] at hi
      exact (hI.pi b i (by omega) (by omega)).1
    · cases ip
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (by simpa using he)
        simp only [List.getElem_zip]
        simp only [List.length_zip] at hi
        exact hI.po rfl b i (by omega) (by omega)
      · simp at he

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG2
/-!
# q850 Task B (vr_tag): the refined tag state `VG`, `vr_sec_pf2` (with the remaining requests), the kind dispatch

```
22ec ldr  w8, [sp, #68]        ; kind
22f0 cbz  w8, 0x2340           ; sealv
22f4 cmp  w8, #2
22f8 b.ne 0x2394               ; openv
22fc ...                       ; openvd
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **The secret phase**, with the requests left for the tag. -/
theorem vr_sec_pf2_q850v_oai (hz : VEnv k H E C env p s Y kind vs j) {j2 : Nat} {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {W : Bool → State}
    (hW : VT H E C env p s Y kind vs j2 ads ios adl iol ip W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (h : ∀ nb aa ia abs ibs obs V, VSec H E C env p s Y kind vs ads ios adl iol ip nb aa ia abs ibs obs V →
      CR p (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)) (vtagR kind vs ios) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  vs_all hz hW hp fun nb aa ia abs ibs obs _ _ _ V hI hl hl' hUF hA hWF => by
    have hcr := hI.cr
    rw [hl', vRI, List.drop_length, List.flatMap_nil, List.nil_append] at hcr
    exact h nb aa ia abs ibs obs V (vsec_of hz hW hI hl hl' hUF hA hWF) hcr

end Q850.Vec
end

theorem solution : type_of% @Q850.Vec.vr_sec_pf2_q850v_oai := @Q850.Vec.vr_sec_pf2_q850v_oai

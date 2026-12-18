-- Prove2me | solution 1 for Q850.Vec.vr_frees_q850v
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T21:38:05.98801+00:00
-- url     : https://prove2.me/submissions/091659cb-1177-4e75-8e2d-2c4ac487a620

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000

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
-- module Solutions.Q850V3.Q810D.Q796.WriteMain
/-!
# q796: `write(1, sp + 0x98, n)` from `main`'s own frame (`n ≤ 8`)

The `err` command and the shared status block write their bytes from `main`'s local at
`x29 - 8 = sp + 0x98`. `wm_call` crosses the call under `CallInv` (adapted from q788's `wu_call`,
whose buffer is in `write_u64`'s frame).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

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

/-! ## Memory -/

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

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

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
-- module Solutions.Q850V3.Q810D.Q804.NewGrow
/-!
# q804 `new:`: the table's growth (`0x1001afc`-`0x1001b24`), to `GAt`

```
1001afc lsl  x8, x24, #1            ; ubfm x8, x24, #63, #62
1001b00 cmp  x24, #0
1001b04 mov  w9, #4
1001b08 csel x23, x9, x8, eq        ; nc = cap ? 2 * cap : 4
1001b0c lsl  x1, x23, #4            ; 16 * nc
1001b10 bl   realloc
1001b14 cbz  x0, 0x1002974          ; dead (a fresh block is not null)
1001b18 adrp x8, 0x1011000
1001b1c str  x0, [x8, #8]           ; slots
1001b20 adrp x8, 0x1011000
1001b24 str  x23, [x8, #0x18]       ; cap
```
`realloc` is `HeapOk_v2.realloc` of the table block (capacity `≠ 0`) or `HeapOk_v2.realloc_null`
(capacity `0`, table `NULL`). The allocator contract is used for the program actually run, so
`grow_path'` takes `HeapOk_v2 (kernelProgram k) H`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-! ## `realloc` under `XI` -/

/-! ## Facts for the post-call part -/

theorem gr_post_mono {L : Live} {lo : BitVec 64} {X Y : BitVec 64 → Prop} {s₀ s : State}
    (h : HeapCallPost env L lo X X s₀ s) (hXY : ∀ a, X a → Y a) :
    HeapCallPost env L lo Y Y s₀ s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, memFrame_mono h2 fun a ha => ?_, fun a ha => h3 a ?_, h4⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY a ha))))
  · rcases ha with ha | ⟨ha, hn⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, fun hx => hn (hXY a hx)⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewFree
/-!
# q804 `new:`: `OPENSSL_free(u)` of an `OPENSSL_malloc` block under `XI` (`xcall_free`), and
`xcallOut` (a `CtCallOut` contract under `XI`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `OPENSSL_free(u)` under `XI`, of the block at index `idx` (`(u - 8, req + 8)`, prefix public). -/
theorem xcall_free {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req idx : Nat) (lo u : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslFreeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslFreeAddr)
    (hne : r ≠ osslFreeAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = u)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hblk : blockAt L idx = some (u - 8#64, req + 8))
    (hpre : ∀ b, readLe (T b).mem (u - 8#64) 8 = req)
    (hprs : ∀ a, OsslPrefix u a → ¬ S.mem a)
    (h : ∀ U : Bool → State, XI (S.minusMem (InRange (u - 8#64) (req + 8))) U →
      (∀ b, HeapCallPost env L lo (InRange (u - 8#64) (req + 8)) (InRange (u - 8#64) (req + 8))
          (T b) (U b) ∧
        HInv env (L.eraseIdx idx) R (bb + freePhysRefund (req + 8)) (nn + mapCountCost (req + 8))
          (tt + mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := fArgs S L R bb nn tt req idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, fun a ha hs => hhs a ha hs, hstk b⟩, ⟨?_, ?_⟩, fun a ha hs => hprs a (by rw [← h0 b]; exact ha) hs⟩
    · obtain ⟨s1, s2, s3⟩ := hstk b
      exact ⟨by simp only [pp, fArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
    · show blockAt L idx = some ((T b).regs.read 0#5 - 8#64, req + 8); rw [h0 b]; exact hblk
    · show readLe (T b).mem ((T b).regs.read 0#5 - 8#64) 8 = req; rw [h0 b]; exact hpre b
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e, -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hsub' : ((heapSecOut pp (T false)).minusMem
      (fun a => ∃ e, blockAt pp.L pp.idx = some e ∧ InRange e.1 e.2 a)).Sub
      (S.minusMem (InRange (u - 8#64) (req + 8))) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := hsub
    refine ⟨s1, s2, s3, s4, fun a ha => ⟨s5 a ha.1, fun hk => ha.2 ⟨_, hblk, hk⟩⟩⟩
  have hX' : XI (S.minusMem (InRange (u - 8#64) (req + 8))) U :=
    ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hpost b).2.1]; exact (hX.good b).2.2⟩, hil,
      fun b => envOk_of_kept (hX.envok b) (hpost b).1, lowEq_mono hsub' hlowU⟩
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e, he, hp, hi⟩ := (hpost b).2.2
  have : e = (u - 8#64, req + 8) := by
    have := hblk.symm.trans he
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩

end Q804.New
end

section
-- module Solutions.Q850V3.Q810D.Q804.NewFinA
/-!
# q804 `new:`: `0x1001bf8`-`0x1001c0c`, from `FAt` to `FinAt` (`OPENSSL_free` of the key, the
`live` byte)

```
1001bf8 mov  x0, x24
1001bfc bl   OPENSSL_free
1001c00 cmp  w25, #0
1001c04 mov  w0, w25
1001c08 cset w8, ne                ; csinc w8, wzr, wzr, eq
1001c0c strb w8, [x23, #9]
1001c10 bl   status                ; (stat_part)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem eraseIdx_mid {α : Type} (A B : List α) (k : α) : (A ++ [k] ++ B).eraseIdx A.length = A ++ B := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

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
-- module Solutions.Q850V3.SealBA2
/-!
# q850 `seal:`/`open:`: the AEAD call's arguments (`0x1002d14` to the `bl`)

```
1d14 ldr  x8, [x21, #8]          ; the slot table
1d18 lsl  x9, x26, #4
1d1c stur xzr, [x29, #-16]       ; out_len = 0
1d20 ldr  x0, [x8, x9]           ; the slot's context
1d24 cbz  w28, 1d54              ; open
o    ldur x3, [x29, #-24]        ; mo        (o = 1d28 seal, 1d54 open)
o+4  ldr  x4, [sp, #32]          ; nonce
o+8  sub  x2, x29, #16           ; &out_len
o+c  mov x1, x25 ; mov x5, x20 ; mov x6, x24 ; mov x7, x19
o+1c str  x27, [sp, #8]          ; ad_len
o+20 str  x22, [sp]              ; ad
o+24 bl   EVP_AEAD_CTX_seal / _open
```

Generic steps under `XI S` (`S` holding `x0`-`x18`): `xL` (load), `xR` (register), `xS` (64-bit
store of a value known in both runs). `aead_pre`: from `0x1002d14` to the callee's entry, the state
`{T b with regs := aeadRegs …, pc := aeadTgt sealing, mem := aeadMem …}`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem xi_bl {S : Secrets} {T : Bool → State} (hX : XI S T) (r tgt : BitVec 64) :
    XI S (fun b => blS r tgt (T b)) :=
  xi_regs' hX (fun b => (T b).regs.write 30#5 r) tgt fun i hi => by
    rw [rd_write, rd_write]; split
    · rfl
    · exact hX.low.1 i hi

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
-- module Solutions.Q850V3.SealBQ1
/-!
# q850 `seal:`/`open:` (prover H): `BR` across `OPENSSL_free` (`br_free`)

GENERIC `br_free`: `BR` at the `bl OPENSSL_free` with `Lx = A ++ [blk u m] ++ B` and the call's
`HeapCallPost` (footprint and freed range the block) and allocator invariant at
`eraseIdx (p.L ++ A).length` give `BR` at the return with `Lx = A ++ B` and the block's credits
back. `nfp_free`: what the call leaves alone (the frame, the other live blocks, the queue's
statics).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem pw_mid {X B : Live} {f : BitVec 64 × Nat}
    (h : (X ++ f :: B).Pairwise (fun e g => ∀ a, InRange e.1 e.2 a → ¬ InRange g.1 g.2 a)) :
    ∀ e ∈ X ++ B, ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  intro e he a ha hf
  rw [List.pairwise_append] at h
  rcases List.mem_append.1 he with he | he
  · exact h.2.2 e he f (List.mem_cons_self) a ha hf
  · rw [List.pairwise_cons] at h
    exact h.2.1.1 e he a hf ha

theorem lx_eq (L A B : Live) (f : BitVec 64 × Nat) : L ++ (A ++ [f] ++ B) = (L ++ A) ++ f :: B := by
  simp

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

theorem x29_off (a : Nat) (off : BitVec 64) (h : (0x90#64 : BitVec 64) + off = BitVec.ofNat 64 a) :
    vq p + 0x90#64 + off = vq p + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, h]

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

theorem lk64 {p : DrvArgs} {Lx : Live} {X : Nat → Prop} {W W' : Bool → State}
    (hK : LKeep p Lx X W W') (b : Bool) (c : Nat) (hc : c + 8 ≤ 0xf0) (hX : ∀ i, i < 8 → ¬ X (c + i)) :
    (W' b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
  Q786.read64_congr (P := fun a => ∃ i, i < 8 ∧ a = vq p + BitVec.ofNat 64 (c + i))
    (fun a ⟨i, hi, e⟩ => e ▸ hK.fr b (c + i) (by omega) (hX i hi)) _
    (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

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
-- module Solutions.Q850V3.VecLA
/-!
# q850 Task B: flat states under `XI` for `list` (`0x10038d0`-`0x1003a78`)

`lst U R sp pc ps m` is a state over a base `U` with registers, `sp`, `pc`, flags and memory given.
Under `XI S` with every register `x0`-`x18` and the flags secret:
* `lstepP`: an effect-free (DIT-covered) instruction (registers, `sp`, flags, `pc`);
* `lldbW`: `ldrb` with write-back (the caller gives the executor's equation);
* `lstr64`: a 64-bit store of a value known in both runs;
* `lstp`: `stp xa, xc, [sp, #oo]` (values known in both runs);
* `lldp`: `ldp xa, xc, [sp, #oo]` (values known in both runs).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok Q804.New

namespace Q850.Vec

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem drv_regs {p : DrvArgs} (i : BitVec 5) : (drvSec p false).regs i ↔ i.toNat ≤ 18 := by
  simp [drvSec]

theorem pub_of {p : DrvArgs} {R : Bool → RegFile} (h : Pub R) :
    ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
  fun i hi => h i fun h' => hi ((drv_regs i).2 h')

/-- The registers outside `x0`-`x18` of a pair under `XI drvSec`. -/
theorem xpub {p : DrvArgs} {T : Bool → State} (hX : XI (drvSec p false) T) : Pub (fun b => (T b).regs) :=
  fun j hj => hX.low.1 j fun h => hj ((drv_regs j).1 h)

theorem pub_w {R : Bool → RegFile} (h : Pub R) (d : BitVec 5) (v : Bool → BitVec 64)
    (hv : d.toNat ≤ 18 ∨ v false = v true) : Pub (fun b => (R b).write d (v b)) := by
  intro j hj
  by_cases e : j = d
  · subst e; rw [rws, rws]
    rcases hv with h1 | h1
    · exact absurd h1 hj
    · exact h1
  · rw [rwn _ _ e, rwn _ _ e]; exact h j hj

theorem pub_w' {R : Bool → RegFile} (h : Pub R) (d : BitVec 5) (v : BitVec 64) :
    Pub (fun b => (R b).write d v) := pub_w h d (fun _ => v) (Or.inr rfl)

/-- One effect-free instruction on flat states. -/
theorem lstepP {p : DrvArgs} {U : Bool → State} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (sa sb pc' : BitVec 64) (psa psb : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = []) (hnl : NLo o)
    (hX : XI (drvSec p false) (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) =
      lst (U b) (Rb b) sb pc' (psb b) (m b))
    (hpub : Pub Rb)
    (h : XI (drvSec p false) (fun b => lst (U b) (Rb b) sb pc' (psb b) (m b)) →
      TReach k St (fun b => lst (U b) (Rb b) sb pc' (psb b) (m b)) Q) :
    TReach k St (fun b => lst (U b) (Ra b) sa (BitVec.ofNat 64 (0x1001000 + o)) (psa b) (m b)) Q :=
  tstepA _ o i (fun b _ => lst (U b) (Rb b) sb pc' (psb b) (m b)) hdec rfl ho h4 hi hcov hbase hX.good
    (fun _ => rfl) (fun b => not_stop htl (hX.good b).2.1 hnl.1 hnl.2) hx
    (h (xi_congr (fun b => rfl) (xi_regs hX Rb sb pc' psb (pub_of hpub) (fun h => absurd trivial h))))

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

theorem lcap_zero : lcap 0 = 0 := by simp [lcap, caps_zero]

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

section
variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- **GENERIC** libc `free(ptr)` of the live block at index `idx` under `XI`. -/
theorem xfree (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt idx : Nat) (lo : BitVec 64)
    (e : BitVec 64 × Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = freeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites freeAddr)
    (hne : r ≠ freeAddr)
    (hblk : blockAt L idx = some e) (h0 : ∀ b, (T b).regs.read 0#5 = e.1)
    (hfree : ∀ a, InRange e.1 e.2 a → ¬ S.mem a)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (InRange e.1 e.2) (InRange e.1 e.2) (T b) (U b) ∧
        H env (L.eraseIdx idx) R (bb + freePhysRefund e.2) (nn + mapCountCost e.2)
          (tt + mapByteCost e.2) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := lfArgs S L R bb nn tt idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hH.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), hstk b, hstko b⟩,
      ⟨e, hblk, h0 b, fun a ha hs => hfree a ha hs⟩⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e', -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e', he', hp, hi⟩ := (hpost b).2.2
  have : e' = e := by
    have := hblk.symm.trans he'
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩

/-- **GENERIC** libc `free(NULL)` under `XI`. -/
theorem xfree_null (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = freeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites freeAddr)
    (hne : r ≠ freeAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = 0#64)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        H env L R bb nn tt (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := lfArgs S L R bb nn tt 0 lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hH.free_null env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), hstk b, hstko b⟩, h0 b⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)

end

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

theorem lblk_cost (a : BitVec 64) (K : Nat) (hK : K ≠ 0) :
    lblk a K = [(a, 8 * lcap K)] ∧ Q850.Seal.costP (lblk a K) = freePhysRefund (8 * lcap K) ∧
    Q850.Seal.costC (lblk a K) = mapCountCost (8 * lcap K) ∧
    Q850.Seal.costB (lblk a K) = mapByteCost (8 * lcap K) := by
  simp [lblk, hK, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, freePhysRefund]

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

/-- What an allocator call from `do_vec`'s frame keeps (`L1` the blocks it may touch). -/
theorem vkeep (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L1 L2 O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : LR H E C env p si (s b) (Y b) (L1 ++ L2) O' Q' bb nn tt c w) (hsp : w.sp = vq p)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive L1 a)
    (hp : HeapCallPost env (p.L ++ (L1 ++ L2)) p.stackLo X X w w') {a : BitVec 64}
    (ha : (env.others a ∧ ¬ InImage a ∧ (vq p).toNat ≤ a.toNat) ∨ InLive L2 a) :
    w'.mem.read8 a = w.mem.read8 a := by
  refine (hp.2.1 a fun h => ?_).2.2
  rcases ha with ⟨ho, hi, hge⟩ | ⟨f, hf, hfa⟩
  · rcases h with h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · have := h.2; rw [hsp] at this; omega
    · exact hi (errno_image h)
    · obtain ⟨e, he, hea⟩ := hX a h
      exact (hr.lx e (List.mem_append_left _ he) a hea).2.1 ho
  · have hlx := hr.lx f (List.mem_append_right _ hf) a hfa
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_r (Q850.Seal.inLive_r ⟨f, hf, hfa⟩))
    · exact hlx.2.2 (heapStatic_image h)
    · rw [hsp] at h
      exact hlx.2.1 ((lfv hz).2.1 a (scr_belowV hz h)).1
    · exact hlx.2.2 (errno_image h)
    · exact lblk_disj hz hr (hX a h) f hf hfa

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

theorem vat_lx {si : Nat} {S : Secrets} {pc : BitVec 64} {Lx Lx' O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : Lx = Lx') :
    VAt H E C env p si kind s Y S pc Lx' O' Q' bb nn tt c W := h ▸ hW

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

theorem rdw32 (st : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    st.readReg .W32 (.gpr d) = ((st.regs.read d).truncate 32).zeroExtend 64 := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, Bool.false_eq_true, if_false]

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

theorem pubR {S : Secrets} {R : Bool → RegFile}
    (h : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  by_cases e : i = d
  · subst e; rw [rws, rws]
  · rw [rwn _ _ e, rwn _ _ e]; exact h i hi

theorem vblk_bnd (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat} (he : e ∈ Lx) :
    e.1.toNat + e.2 ≤ 2 ^ 48 ∧ ∀ a, InRange e.1 e.2 a → ¬ env.others a ∧ ¬ InImage a :=
  ⟨((hz.hH.live env _ _ _ _ _ w hr.inv).2 e (List.mem_append_right _ he)).1,
    fun a ha => ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2⟩⟩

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

/-- The bytes `ea + i` (`i < n`) are in `InRange ea n` (no wrap). -/
theorem ir_self {ea : BitVec 64} {n i : Nat} (hn : ea.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    InRange ea n (ea + BitVec.ofNat 64 i) := by
  have := ea.isLt
  unfold InRange
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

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

theorem blk_mem_oBlks {U : List (BitVec 64 × Nat)} {e : BitVec 64 × Nat} (he : e ∈ U) :
    Q850.Seal.blk e.1 e.2 ∈ oBlks U := List.mem_map_of_mem he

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

theorem ofNat_eq_iff {a c : Nat} (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 c) ↔ a = c := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
  · intro e; rw [e]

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

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecG1
/-!
# q850 Task B (vr_tag): `VLoc` and `VIn` survive a change that keeps the body's blocks and the frame
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- A user range of `U` (blocks `L ++ oBlks U ++ L2`): its bytes and its prefix are in `L ++ oBlks U`. -/
theorem ur_in2 (hz : VEnv k H E C env p s Y kind vs j) {b : Bool} {si : Nat} {L L2 O' : Live}
    {U : List (BitVec 64 × Nat)} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : LR H E C env p si (s b) (Y b) (L ++ oBlks U ++ L2) O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ U) :
    (e.1 - 8#64).toNat + (max e.2 1 + 8) ≤ 2 ^ 48 ∧
    (∀ a, InRange (Q850.Seal.blk e.1 e.2).1 (Q850.Seal.blk e.1 e.2).2 a → InLive (L ++ oBlks U) a) ∧
    (∀ a, InRange e.1 e.2 a → InLive (L ++ oBlks U) a) ∧
    (∀ q, q < 8 → InLive (L ++ oBlks U) (e.1 - 8#64 + BitVec.ofNat 64 q)) := by
  have hm : Q850.Seal.blk e.1 e.2 ∈ L ++ oBlks U := List.mem_append_right _ (blk_mem_oBlks he)
  have hbb := (vblk_bnd hz hr (List.mem_append_left _ hm)).1
  obtain ⟨pp1, pp2⟩ := Q850.Seal.blk_parts0 hbb
  exact ⟨hbb, fun a ha => ⟨_, hm, ha⟩, fun a ha => ⟨_, hm, pp1 a ha⟩, fun q hq => ⟨_, hm, (pp2 q hq).1⟩⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX1
/-!
# q850 Task B (VecX1): `LR` lemmas with a general queue `O'` (the queue's first-use blocks `N` live in `Lx`)

* `lr_call'`: `lr_call` with the queue's blocks only required off the call's footprint.
* `lr_step'`: `LR` across a step changing memory only in the scratch stack or in body blocks off `O'`,
  the OS state changed only in its trace (a `write`).
* `vnfp`: what `OPENSSL_free` of a middle block `f` of `A ++ [f] ++ B` leaves alone (from `sp = vq`).
* `lr_free`: `LR` across `OPENSSL_free` of `f`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}
  {si : Nat} {s0 y : State} {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}

theorem lr_call' (hz : VEnv k H E C env p s Y kind vs j) {w v : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w)
    (hsp : ∀ a, stackBelow p.stackLo w.sp a → DrvScratch p a)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → InLive Lx a)
    (hOk : ∀ a, InLive O' a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a)
    (hp : HeapCallPost env (p.L ++ Lx) p.stackLo X X w v)
    {Lx' : Live} {bb' nn' tt' : Nat} (hi : H env (p.L ++ Lx') p.R bb' nn' tt' v)
    (hlx : ∀ e ∈ Lx', ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a)
    (hek : EnvKept w v) :
    LR H E C env p si s0 y Lx' O' Q' bb' nn' tt' c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  -- what the call leaves alone
  have nL : ∀ a, InLive p.L a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a := fun a ha h => by
    rcases h with h | h | h | h | h
    · exact h.1 (Q850.Seal.inLive_l ha)
    · exact (hLo a ha).2 (heapStatic_image h)
    · exact (hLo a ha).1 (hSc a (hsp a h)).1
    · exact (hLo a ha).2 (errno_image h)
    · exact (hLx a (hX a h)).2.2 ha
  have nE : ∀ a, ErrStatic a → ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a := fun a ha h => by
    have hi := errStatic_image ha
    rcases h with h | h | h | h | h
    · exact h.2.2 hi
    · exact (Q850.Seal.errS_facts ha).1 h
    · exact (hSc a (hsp a h)).2 hi
    · exact (Q850.Seal.errS_facts ha).2 h
    · exact (hLx a (hX a h)).2.1 hi
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w X a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.2.1 a ha
  have hfs : v.os.fs = w.os.fs := hp.2.2.2.2.1
  refine ⟨hi, ?_, hlx, ?_, ?_, envKept_trans hr.ek hek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.2.2.2.1.trans hr.osk.1, hp.2.2.2.2.2.2.1.trans hr.osk.2.1,
      hp.2.2.2.2.2.2.2.1.trans hr.osk.2.2.1, hp.2.2.2.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (hOk a ha)
  · refine memFrame_mono (memFrame_trans hr.mf hp.2.1) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl ⟨fun h' => h.1 (Q850.Seal.inLive_l h'), h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (hsp a h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl ⟨(hLx a (hX a h)).2.2, (hLx a (hX a h)).1, (hLx a (hX a h)).2.1⟩
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.2.2.1 a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.2.2.1 a (Or.inr ⟨Q850.Seal.inLive_l ha, fun hx => (hLx a (hX a hx)).2.2 ha⟩)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha =>
      hkp a (nL a (hCx x hx a ha))

/-- GENERIC: `LR` across a step changing memory only in `F` (scratch, or body blocks off `O'`), the OS state
changed only in its trace. -/
theorem lr_step' (hz : VEnv k H E C env p s Y kind vs j) {w w' : State}
    (hr : LR H E C env p si s0 y Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    {F : BitVec 64 → Prop} (hF : ∀ a, F a → DrvScratch p a ∨ (InLive Lx a ∧ ¬ InLive O' a))
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hos : ∃ t, w'.os = { w.os with trace := t }) :
    LR H E C env p si s0 y Lx O' Q' bb nn tt c w' := by
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  obtain ⟨t, hos⟩ := hos
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hLo' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a := fun a ⟨e, he, ha⟩ =>
    ((hl.2 e he).2 a ha).2.1
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSc a h).2
    · exact (hLx a h.1).2.1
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
    · exact hL (Q850.Seal.inLive_r h.1)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact hLo' a (hO' a ha) (hSc a h).1
      · exact h.2 ha
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl ⟨(hLx a h.1).2.2, (hLx a h.1).1, (hLx a h.1).2.1⟩
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSc a h).1
    · exact (hLx a h.1).2.2 (hCx x hx a ha)

/-- What `OPENSSL_free` of the middle block `f` (from `sp = vq p`) leaves alone. -/
theorem vnfp (hz : VEnv k H E C env p s Y kind vs j) {A B : Live} {f : BitVec 64 × Nat} {w : State}
    (hr : LR H E C env p si s0 y (A ++ [f] ++ B) O' Q' bb nn tt c w) (hsp : w.sp = vq p) {a : BitVec 64}
    (ha : (env.others a ∧ ¬ InImage a ∧ (vq p).toNat ≤ a.toNat) ∨ InLive (p.L ++ (A ++ B)) a) :
    ¬ HeapCallFp env (p.L ++ (A ++ [f] ++ B)) p.stackLo w (InRange f.1 f.2) a := by
  obtain ⟨hLo, hSc, -, -⟩ := lfv hz
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hpw := hl.1
  rw [Q850.Seal.lx_eq] at hpw
  have hd : ∀ a, InLive (p.L ++ (A ++ B)) a → ¬ InRange f.1 f.2 a := by
    rintro a ⟨e, he, ha⟩
    refine Q850.Seal.pw_mid (X := p.L ++ A) (B := B) (f := f) hpw e ?_ a ha
    simpa [List.append_assoc] using he
  have hf : ∀ a, InRange f.1 f.2 a → ¬ env.others a ∧ ¬ InImage a := fun a ha =>
    ⟨(hr.lx f (by simp) a ha).2.1, (hr.lx f (by simp) a ha).2.2⟩
  intro h
  rcases ha with ⟨ho, hi, hge⟩ | hL
  · rcases h with h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · have := h.2; rw [hsp] at this; omega
    · exact hi (errno_image h)
    · exact (hf a h).1 ho
  · obtain ⟨e, he, hea⟩ := hL
    have hlv := (hl.2 e (by
      simp only [List.mem_append, List.mem_singleton] at he ⊢
      rcases he with he | he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inl he))
      · exact Or.inr (Or.inr he))).2 a hea
    rcases h with h | h | h | h | h
    · exact h.1 ⟨e, by
        simp only [List.mem_append, List.mem_singleton] at he ⊢
        rcases he with he | he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl (Or.inl he))
        · exact Or.inr (Or.inr he), hea⟩
    · exact hlv.2.2 (heapStatic_image h)
    · rw [hsp] at h
      exact hlv.2.1 (hSc a (scr_belowV hz h)).1
    · exact hlv.2.2 (errno_image h)
    · exact hd a ⟨e, he, hea⟩ h

/-- GENERIC: `LR` across `OPENSSL_free` of the middle block `f` (from `sp = vq p`). -/
theorem lr_free (hz : VEnv k H E C env p s Y kind vs j) {A B : Live} {f : BitVec 64 × Nat} {w v : State}
    (hr : LR H E C env p si s0 y (A ++ [f] ++ B) O' Q' bb nn tt c w) (hsp : w.sp = vq p)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (hp : HeapCallPost env (p.L ++ (A ++ [f] ++ B)) p.stackLo (InRange f.1 f.2) (InRange f.1 f.2) w v)
    (hi : H env ((p.L ++ (A ++ [f] ++ B)).eraseIdx (p.L ++ A).length) p.R
      (bb + freePhysRefund f.2) (nn + mapCountCost f.2) (tt + mapByteCost f.2) v)
    (hek : EnvKept w v) :
    LR H E C env p si s0 y (A ++ B) O' Q' (bb + mallocPhysCost f.2) (nn + mapCountCost f.2)
      (tt + mapByteCost f.2) c v := by
  have e : (p.L ++ (A ++ [f] ++ B)).eraseIdx (p.L ++ A).length = p.L ++ (A ++ B) := by
    rw [show p.L ++ (A ++ [f] ++ B) = (p.L ++ A) ++ [f] ++ B by simp, eraseIdx_mid]
    simp
  rw [e] at hi
  refine lr_call' hz hr (fun a h => by rw [hsp] at h; exact scr_belowV hz h)
    (fun a ha => ⟨f, by simp, ha⟩) (fun a ha => vnfp hz hr hsp (Or.inr (hO' a ha))) hp hi
    (fun e he a ha => hr.lx e (by
      simp only [List.mem_append, List.mem_singleton] at he ⊢
      rcases he with he | he
      · exact Or.inl (Or.inl he)
      · exact Or.inr he) a ha) hek

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX2
/-!
# q850 Task B (VecX2): GENERIC `OPENSSL_free` of a body block under `VAt` (`vfree`), any queue `O'`

`vfree`: from `VAt (addMem drvSec (InRange u m ∨ R))` at a `bl OPENSSL_free` (offset `obl`, `x0 = u`,
`Lx = A ++ [blk u m] ++ B`, the prefix `max m 1`) to `VAt (addMem drvSec R)` at `obl + 4` with
`Lx = A ++ B` and the block's credits back; `x19`-`x29`, the frame bytes `VFr` and the other blocks kept.
The Vec port of Seal's `bfree'`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **GENERIC `OPENSSL_free(u)`** of the body block `blk u m` under `VAt`. -/
theorem vfree (hz : VEnv k H E C env p s Y kind vs j)
    {R : BitVec 64 → Prop} {A B O' : Live} {u : BitVec 64} {m : Nat}
    (hR : ∀ a, R a → InLive (A ++ B) a)
    {obl : Nat} {offf : BitVec 64} (hfc : Q850.Seal.FreeCode obl offf)
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) (fun a => InRange u m a ∨ R a))
      (BitVec.ofNat 64 (0x1001000 + obl)) (A ++ [Q850.Seal.blk u m] ++ B) O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (h0 : ∀ b, (W b).regs.read 0#5 = u)
    (hpre : ∀ b, readLe (W b).mem (u - 8#64) 8 = max m 1)
    (h : ∀ U : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (addMem (drvSec p false) R)
        (BitVec.ofNat 64 (0x1001000 + (obl + 4))) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
        (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c U →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) →
      (∀ b a, VFr p a ∨ InLive (A ++ B) a → (U b).mem.read8 a = (W b).mem.read8 a) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, h4⟩ := hfc
  obtain ⟨hlo, h48, hq, -⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hal0 := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hal := vq_al hal0 hsp0
  let M : BitVec 64 → Prop := fun a => InRange u m a ∨ R a
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = BitVec.ofNat 64 (0x1001000 + (obl + 4)) := by simp only [r, Nat.add_assoc]
  have hrne : r ≠ osslFreeAddr := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [r, osslFreeAddr, BitVec.toNat_ofNat] at this
    omega
  have hspW : ∀ b, (W b).sp = vq p := fun b => (hW.r b).sp
  have hmem : Q850.Seal.blk u m ∈ A ++ [Q850.Seal.blk u m] ++ B := by simp
  have hbb := vblk_bnd hz (lr_of_vr (hW.r false)) hmem
  have hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48 := by simpa [Q850.Seal.blk] using hbb.1
  obtain ⟨hu8, hun, hue⟩ := Q850.Seal.blk_bnd0 hb
  have hUin : ∀ a, InRange u m a → InRange (u - 8#64) (max m 1 + 8) a := fun a ha => by
    unfold InRange at *; rw [hue]; have := Nat.le_max_left m 1; omega
  have hsub : ∀ a, InLive (A ++ B) a → InLive (A ++ [Q850.Seal.blk u m] ++ B) a := by
    rintro a ⟨e, he, hea⟩
    refine ⟨e, ?_, hea⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr he
  have hML : ∀ a, M a → InLive (A ++ [Q850.Seal.blk u m] ++ B) a := fun a ha => by
    rcases ha with ha | ha
    · exact ⟨Q850.Seal.blk u m, hmem, hUin a ha⟩
    · exact hsub a (hR a ha)
  have hF : ∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => (hW.r false).lx (Q850.Seal.blk u m) hmem a ha
  have hOx : ∀ a, InLive O' a → InLive (p.L ++ (A ++ [Q850.Seal.blk u m] ++ B)) a := fun a ha => by
    obtain ⟨e, he, hea⟩ := hO' a ha
    refine ⟨e, ?_, hea⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl (Or.inl he))
    · exact Or.inr (Or.inr he)
  let T : Bool → State := fun b => blS r osslFreeAddr (W b)
  have hT : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (A ++ [Q850.Seal.blk u m] ++ B) O' Q' bb nn tt c (T b) :=
    fun b => lr_step' hz (lr_of_vr (hW.r b)) hOx (F := fun _ => False) (fun _ h => h.elim)
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl ⟨_, rfl⟩
  have hspT : ∀ b, (T b).sp = vq p := hspW
  have hdisj : ∀ a, InLive (p.L ++ (A ++ B)) a → ¬ InRange (u - 8#64) (max m 1 + 8) a := fun a ha hin =>
    vnfp hz (hT false) (hspT false) (Or.inr ha) (Or.inr (Or.inr (Or.inr (Or.inr hin))))
  refine bl_step htl obl offf osslFreeAddr hdec (by omega) h4 (Q850.Seal.nl_29 obl hlo1 (by omega)) htgt
    hW.xi.good (fun b => hW.pc b) ?_
  refine xcall_free hz.hO htl env (p.L ++ (A ++ [Q850.Seal.blk u m] ++ B)) p.R bb nn tt (max m 1)
    (p.L ++ A).length p.stackLo u (Q850.Seal.xi_bl hW.xi r osslFreeAddr) hcl (fun _ => rfl)
    (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hal) r
    (fun b => by show ((W b).regs.write 30#5 r).read 30#5 = r; rw [rws]) hra hrne
    (fun b => by show ((W b).regs.write 30#5 r).read 0#5 = u; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => (hT b).inv) (fun a ha => ?_) (fun b => ?_) (fun b a ha => ?_) (fun a ha => ?_)
    (fun b => vhooks hz (hT b)) (fun a ha hs => ?_) ?_ (fun b => hpre b) (fun a ha hs => ?_) ?_
  · rcases ha with (⟨x, hx, hq'⟩ | h) | h
    · exact Or.inl (Q850.Seal.inLive_l (hCx x hx a hq'))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (Q850.Seal.inLive_r (hML a h))
  · refine ⟨?_, ?_, fun a ha => ?_⟩
    · show _ ≤ (W b).sp.toNat
      rw [hspW b, hq]; simp only [osslStackNeed, heapStackNeed, ctxStackNeed, drvStackNeed] at hlo ⊢; omega
    · show (W b).sp.toNat ≤ _
      rw [hspW b, hq]; simp only [mainFrameSize] at h48 ⊢; omega
    · have ha' : stackBelow p.stackLo (vq p) a := by rw [← hspW b]; exact ha
      exact lr_rw hz (hT b) (scr_belowV hz ha')
  · have ha' : stackBelow p.stackLo (vq p) a := by rw [← hspW b]; exact ha
    exact (hSc a (scr_belowV hz ha')).1
  · have ha' : stackBelow p.stackLo (vq p) a := by rw [← hspW false]; exact ha
    exact Or.inl (Or.inr (scr_belowV hz ha'))
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq'⟩ | h) | h
    · exact (hLo a (hCx x hx a hq')).2 hi
    · exact (hSc a h).2 hi
    · obtain ⟨e, he, hea⟩ := hML a h
      exact ((hT false).lx e he a hea).2.2 hi
  · simp [blockAt, Q850.Seal.blk]
  · have hP : InRange (u - 8#64) (max m 1 + 8) a := by
      unfold OsslPrefix InRange at ha; unfold InRange; omega
    have hb := hF a hP
    rcases hs with (⟨x, hx, hq'⟩ | h) | h
    · exact hb.1 (hCx x hx a hq')
    · exact hb.2.1 (hSc a h).1
    · rcases h with h | h
      · unfold OsslPrefix InRange at ha; unfold InRange at h; rw [hue] at ha; omega
      · exact hdisj a (Q850.Seal.inLive_r (hR a h)) hP
  intro U hXU hpost hek
  have hab := fun b => (hpost b).1.1
  have hU : ∀ b, VR H E C env p (vs.getD 0 0) (s b) (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
      (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    vr_of_lr (lr_free hz (f := Q850.Seal.blk u m) (hT b) (hspT b) hO' (hpost b).1 (hpost b).2 (hek b).1)
      ((hab b).2.2.1.trans (hspT b))
  have hkeep : ∀ b a, VFr p a ∨ InLive (A ++ B) a → (U b).mem.read8 a = (W b).mem.read8 a := by
    intro b a ha
    refine ((hpost b).1.2.1 a (vnfp hz (f := Q850.Seal.blk u m) (hT b) (hspT b) ?_)).2.2
    rcases ha with ha | ha
    · obtain ⟨h1, h2, -, h4⟩ := vfr_facts hz ha
      exact Or.inl ⟨h1, h2, h4⟩
    · exact Or.inr (Q850.Seal.inLive_r ha)
  have hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
    fun b i h1 h2 => by
      rw [(hab b).2.2.2.1 i h1 h2]
      show ((W b).regs.write 30#5 r).read i = _
      exact rwn _ _ (fun e => by subst e; simp at h2)
  refine h U (vat_of hW (xi_mono hXU ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩)
    (fun b => by rw [(hab b).2.1, ← er]; show ((W b).regs.write 30#5 r).read 30#5 = r; rw [rws])
    hU (fun b => hcs b 29#5 (by decide) (by decide)) (fun b a ha => hkeep b a (Or.inl ha))) hcs hkeep
  obtain ⟨h1 | h1 | h1, h2⟩ := ha
  · exact Or.inl h1
  · exact absurd (hUin a h1) h2
  · exact Or.inr h1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX3
/-!
# q850 Task B (VecX3): the frees' state `VFS` and one `OPENSSL_free` on it (`vfs_free`)

* `usec_snd`, `cost_oBlks`, `vtail_map`, **`vfcr`**: the body's blocks and the queue's first use fit in the
  credits (from `tokReqs`), so the frees give the credits back exactly.
* `VFS … U' pc W0 W`: `VAt` with the user ranges `U'` left (secrets `secU p U'`, `Lx = lsts ++ oBlks U' ++ N`),
  the credits fit, memory agrees with `W0` on the frame and the blocks left.
* `vfs_of_vc`: `VC` at `0x100351c` gives `VFS (uSec ++ uTag)` with `W0 = W`.
* **`vfs_free`**: `bl OPENSSL_free` of the entry `(u, m)` of `U' = A' ++ [(u, m)] ++ B'`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem usec_snd {nl : Nat} {ads ios : List Nat} {ip : Bool} {nb aa ia : BitVec 64}
    {abs ibs obs : List (BitVec 64)}
    (hl1 : abs.length = ads.length) (hl2 : ibs.length = ios.length) (hl3 : obs.length = ios.length) :
    (uSec nl ads ios ip nb aa ia abs ibs obs).map Prod.snd =
      [nl, 16 * ads.length] ++ ads ++ [24 * ios.length] ++ ios.flatMap (fun l => l :: if ip then [] else [l]) := by
  have e1 : (abs.zip ads).map Prod.snd = ads := List.map_snd_zip (by omega)
  have e2 : ((ibs.zip obs).zip ios).map Prod.snd = ios := List.map_snd_zip (by simp; omega)
  have e3 : ∀ e : (BitVec 64 × BitVec 64) × Nat,
      ((e.1.1, e.2) :: (if ip then [] else [(e.1.2, e.2)])).map Prod.snd =
        (fun l => l :: if ip then [] else [l]) e.2 := fun e => by cases ip <;> simp
  unfold uSec
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap, e1, e3]
  rw [show List.flatMap (fun a : (BitVec 64 × BitVec 64) × Nat => a.snd :: if ip = true then [] else [a.snd])
      ((ibs.zip obs).zip ios) = List.flatMap (fun l => l :: if ip = true then [] else [l])
        (((ibs.zip obs).zip ios).map Prod.snd) from by rw [List.flatMap_map], e2]

theorem cost_oBlks (g : Nat → Nat) (U : List (BitVec 64 × Nat)) :
    ((oBlks U).map (fun e => g e.2)).sum = ((U.map Prod.snd).map (fun n => g (max n 1 + 8))).sum := by
  simp [oBlks, Q850.Seal.blk, List.map_map, Function.comp_def]

theorem vtail_map (nl : Nat) (ads ios : List Nat) (ip : Bool) :
    vtail nl ads ios ip = ([nl, 16 * ads.length] ++ ads ++ [24 * ios.length] ++
      ios.flatMap (fun l => l :: if ip then [] else [l])).map oReq := by
  cases ip <;> simp [vtail, List.map_flatMap]
  induction ios <;> simp_all

/-- **The body's blocks and the queue's first use fit in the credits.** -/
theorem vfcr (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {ip : Bool}
    {adl iol : BitVec 64} (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) {nb aa ia tb : BitVec 64}
    {abs ibs obs : List (BitVec 64)}
    (hl1 : abs.length = ads.length) (hl2 : ibs.length = ios.length) (hl3 : obs.length = ios.length)
    {N : Live} (hN : p.O ≠ [] → N = []) :
    Q850.Seal.costP (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++
        uTag kind vs tb)) + firstOf N * errFirstPhys ≤ p.b ∧
    Q850.Seal.costC (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++
        uTag kind vs tb)) + firstOf N * errFirstCount ≤ p.n ∧
    Q850.Seal.costB (lsts adl iol ads ios ++ oBlks (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++
        uTag kind vs tb)) + firstOf N * errFirstBytes ≤ p.t := by
  obtain ⟨c1, c2, c3, -⟩ := vcr0 hz (adl := adl) (iol := iol) hp
  have hf : ∀ e, firstOf N * e ≤ errIfFirst p e := fun e => by
    by_cases hN0 : N = []
    · subst hN0; simp [firstOf]
    · have hO : p.O = [] := Classical.byContradiction fun h => hN0 (hN h)
      simp [firstOf, hN0, errIfFirst, hO]
  have hs := usec_snd (nl := vs.getD 1 0) (ip := ip) (nb := nb) (aa := aa) (ia := ia) hl1 hl2 hl3
  have ht : ∀ g : Nat → Nat, ((uTag kind vs tb).map fun e => g (max e.2 1 + 8)).sum ≤
      ((vtagR kind vs ios).map fun r => g r.size).sum := fun g => by
    unfold uTag vtagR
    by_cases h1 : kind = 1
    · simp [h1]
    · simp [h1, oReq]
  simp only [Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, List.map_append, List.sum_append] at *
  simp only [reqsPhys, reqsCount, reqsBytes, List.map_append, List.sum_append, vtail_map, List.map_map] at c1 c2 c3
  have k1 := cost_oBlks mallocPhysCost (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)
  have k2 := cost_oBlks mapCountCost (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)
  have k3 := cost_oBlks mapByteCost (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs)
  have t1 := ht mallocPhysCost
  have t2 : ((uTag kind vs tb).map fun e => mapCountCost (max e.2 1 + 8)).sum ≤
      ((vtagR kind vs ios).map fun r => mapCountCost r.size + if r.grow then 4 else 0).sum := by
    unfold uTag vtagR
    by_cases h1 : kind = 1
    · simp [h1]
    · simp [h1, oReq]
  have t3 := ht mapByteCost
  rw [hs] at k1 k2 k3
  have g1 := hf errFirstPhys
  have g2 := hf errFirstCount
  have g3 := hf errFirstBytes
  simp only [oBlks, List.map_map, Function.comp_def, Q850.Seal.blk, List.map_append, List.sum_append] at *
  simp only [oReq, Function.comp_def, Bool.false_eq_true, if_false, Nat.add_zero] at c1 c2 c3
  refine ⟨by omega, by omega, by omega⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX4
/-!
# q850 Task B (VecX4): the frees' state `VFS`, `vfs_of_vc`, **`vfs_free`** (one `OPENSSL_free`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vfs_of_vc (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {pc : BitVec 64} {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 pc W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip)) :
    VFS H E C env p s Y kind vs ads ios adl iol N Q2 U pc W W := by
  have hl := hW.loc false
  obtain ⟨c1, c2, c3⟩ := vfcr hz (adl := adl) (iol := iol) (nb := nb) (aa := aa) (ia := ia) (tb := tb) hp
    hl.labs hl.libs hl.lobs hW.nO
  rw [← hW.hU] at c1 c2 c3
  exact ⟨hW.va, c1, c2, c3, hW.nO, hW.nne, fun _ _ _ => rfl⟩

theorem vat_sec {si : Nat} {S S' : Secrets} {pc : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (h : S.Sub S') :
    VAt H E C env p si kind s Y S' pc Lx O' Q' bb nn tt c W :=
  ⟨xi_mono hW.xi h, hW.pc, hW.r, hW.sv, hW.slotv, hW.kindm, hW.x29⟩

theorem vat_cr {si : Nat} {S : Secrets} {pc : BitVec 64} {Lx O' : Live} {Q' : List (BitVec 32)}
    {bb nn tt c bb' nn' tt' : Nat} {W : Bool → State}
    (hW : VAt H E C env p si kind s Y S pc Lx O' Q' bb nn tt c W) (e1 : bb = bb') (e2 : nn = nn') (e3 : tt = tt') :
    VAt H E C env p si kind s Y S pc Lx O' Q' bb' nn' tt' c W := by
  subst e1 e2 e3; exact hW

theorem cost_mid (A B : List (BitVec 64 × Nat)) (L : Live) (u : BitVec 64) (m : Nat) :
    Q850.Seal.costP (L ++ oBlks (A ++ [(u, m)] ++ B)) =
      Q850.Seal.costP (L ++ oBlks (A ++ B)) + mallocPhysCost (max m 1 + 8) ∧
    Q850.Seal.costC (L ++ oBlks (A ++ [(u, m)] ++ B)) =
      Q850.Seal.costC (L ++ oBlks (A ++ B)) + mapCountCost (max m 1 + 8) ∧
    Q850.Seal.costB (L ++ oBlks (A ++ [(u, m)] ++ B)) =
      Q850.Seal.costB (L ++ oBlks (A ++ B)) + mapByteCost (max m 1 + 8) := by
  simp only [Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB, oBlks, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Q850.Seal.blk]
  omega

/-- **`OPENSSL_free(u)`** of the entry `(u, m)` of the user ranges left. -/
theorem vfs_free (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {A' B' : List (BitVec 64 × Nat)} {u : BitVec 64} {m : Nat}
    {obl : Nat} {offf : BitVec 64} (hfc : Q850.Seal.FreeCode obl offf) {W0 W : Bool → State}
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 (A' ++ [(u, m)] ++ B')
      (BitVec.ofNat 64 (0x1001000 + obl)) W0 W)
    (h0 : ∀ b, (W b).regs.read 0#5 = u) (hpre : ∀ b, readLe (W0 b).mem (u - 8#64) 8 = max m 1)
    (h : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2 (A' ++ B')
        (BitVec.ofNat 64 (0x1001000 + (obl + 4))) W0 V →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (W b).regs.read i) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have eL : lsts adl iol ads ios ++ oBlks (A' ++ [(u, m)] ++ B') ++ N =
      (lsts adl iol ads ios ++ oBlks A') ++ [Q850.Seal.blk u m] ++ (oBlks B' ++ N) := by
    simp [oBlks]
  have eL' : (lsts adl iol ads ios ++ oBlks A') ++ (oBlks B' ++ N) = lsts adl iol ads ios ++ oBlks (A' ++ B') ++ N := by
    simp [oBlks]
  have hr0 := lr_of_vr (hW.va.r false)
  have hR : ∀ a, (∃ e ∈ A' ++ B', InRange e.1 e.2 a) →
      InLive ((lsts adl iol ads ios ++ oBlks A') ++ (oBlks B' ++ N)) a := by
    rintro a ⟨e, he, hea⟩
    have hm : Q850.Seal.blk e.1 e.2 ∈ lsts adl iol ads ios ++ oBlks (A' ++ [(u, m)] ++ B') ++ N := by
      refine List.mem_append_left _ (List.mem_append_right _ (blk_mem_oBlks ?_))
      simp only [List.mem_append, List.mem_singleton] at he ⊢
      rcases he with he | he
      · exact Or.inl (Or.inl he)
      · exact Or.inr he
    obtain ⟨hbb, -⟩ := vblk_bnd hz hr0 hm
    refine ⟨Q850.Seal.blk e.1 e.2, ?_, (Q850.Seal.blk_parts0 hbb).1 a hea⟩
    rw [eL']
    exact List.mem_append_left _ (List.mem_append_right _ (blk_mem_oBlks he))
  have hsec : (secU p (A' ++ [(u, m)] ++ B')).Sub
      (addMem (drvSec p false) (fun a => InRange u m a ∨ ∃ e ∈ A' ++ B', InRange e.1 e.2 a)) :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with ha | ⟨e, he, hea⟩
      · exact Or.inl ha
      · simp only [List.mem_append, List.mem_singleton] at he
        rcases he with (he | rfl) | he
        · exact Or.inr (Or.inr ⟨e, List.mem_append_left _ he, hea⟩)
        · exact Or.inr (Or.inl hea)
        · exact Or.inr (Or.inr ⟨e, List.mem_append_right _ he, hea⟩)⟩
  have hV0 := vat_lx (vat_sec hW.va hsec) eL
  have hO' : ∀ a, InLive (p.O ++ N) a → InLive (p.L ++ ((lsts adl iol ads ios ++ oBlks A') ++ (oBlks B' ++ N))) a := by
    rintro a ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact Q850.Seal.inLive_l ((lfv hz).2.2.2 a ⟨e, he, hea⟩)
    · exact Q850.Seal.inLive_r (Q850.Seal.inLive_r (Q850.Seal.inLive_r ⟨e, he, hea⟩))
  have hmu : (u, m) ∈ A' ++ [(u, m)] ++ B' := by simp
  have hpre' : ∀ b, readLe (W b).mem (u - 8#64) 8 = max m 1 := fun b => by
    rw [← hpre b]
    refine readLe_congr fun q hq => hW.km b _ (Or.inr ?_)
    have := (ur_in2 hz (lr_of_vr (hW.va.r b)) hmu).2.2.2 q hq
    exact this
  obtain ⟨e1, e2, e3⟩ := cost_mid A' B' (lsts adl iol ads ios) u m
  refine vfree hz (fun a ha => hR a ha) hfc hV0 hO' h0 hpre' fun V hV hrg hkm => h V ⟨?_, ?_, ?_, ?_, hW.nO,
    hW.nne, fun b a ha => ?_⟩ hrg
  · refine vat_cr (vat_lx hV eL') ?_ ?_ ?_
    · have := hW.cp; rw [e1] at this ⊢; omega
    · have := hW.cn; rw [e2] at this ⊢; omega
    · have := hW.ct; rw [e3] at this ⊢; omega
  · have := hW.cp; rw [e1] at this; omega
  · have := hW.cn; rw [e2] at this; omega
  · have := hW.ct; rw [e3] at this; omega
  · have hsub : InLive (lsts adl iol ads ios ++ oBlks (A' ++ B')) a →
        InLive (lsts adl iol ads ios ++ oBlks (A' ++ [(u, m)] ++ B')) a := by
      rintro ⟨e, he, hea⟩
      refine ⟨e, ?_, hea⟩
      simp only [oBlks, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_cons] at he ⊢
      rcases he with he | he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inl he))
      · exact Or.inr (Or.inr he)
    rcases ha with ha | ha
    · exact (hkm b a (Or.inl ha)).trans (hW.km b a (Or.inl ha))
    · refine (hkm b a (Or.inr ?_)).trans (hW.km b a (Or.inr (hsub ha)))
      rw [eL']
      exact inLive_app_l ha

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX5
/-!
# q850 Task B (VecX5): libc `free` of the first body block with any queue `O'` (`vr_free_pf'`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- **libc `free` of the first body block** (`free(NULL)` for an empty list), from offset `o`. -/
theorem vr_free_pf' (hz : VEnv k H E C env p s Y kind vs j) {o : Nat} {off : BitVec 64}
    (hdec : decode (word o) = some (.bl off)) (ho : o + 8 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o)
    (hoff : BitVec.ofNat 64 (0x1001000 + o) + off = freeAddr)
    (hrs : BitVec.ofNat 64 (0x1001000 + o + 4) ∈ returnSites freeAddr)
    {a : BitVec 64} {m : Nat} {L2 O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o))
      (lblk a m ++ L2) O' Q' bb nn tt c W)
    (hO' : ∀ x, InLive O' x → InLive (p.L ++ L2) x)
    (hx0 : ∀ b, (W b).regs.read 0#5 = a) (ha : m = 0 → a = 0#64)
    (h : ∀ W' : Bool → State,
      VAt H E C env p (vs.getD 0 0) kind s Y (drvSec p false) (BitVec.ofNat 64 (0x1001000 + o + 4)) L2
        O' Q' (bb + Q850.Seal.costP (lblk a m)) (nn + Q850.Seal.costC (lblk a m))
        (tt + Q850.Seal.costB (lblk a m)) c W' →
      LKeep p L2 (fun _ => False) W W' →
      TReach k (fun b => TokStop (s b)) W' (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have pW := xpub hW.xi
  obtain ⟨hlo, h48, hq, hs⟩ := vq_facts hz
  obtain ⟨hLo, hSc, hCx, -⟩ := lfv hz
  have hal := (stack_facts (tokEntry_drvMem hz.he false)).2.2.2
  have hsp0 : 0xf0 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have e0 : W = fun b => lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate
      (W b).mem := funext fun b => by rw [← hW.pc b, ← (hW.r b).sp]; rfl
  have hOx : ∀ x, InLive O' x → InLive (p.L ++ (lblk a m ++ L2)) x := fun x hx => by
    obtain ⟨e, he, hea⟩ := hO' x hx
    rcases List.mem_append.1 he with he | he
    · exact ⟨e, List.mem_append_left _ he, hea⟩
    · exact ⟨e, List.mem_append_right _ (List.mem_append_right _ he), hea⟩
  have hr0 : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (lblk a m ++ L2) O' Q' bb nn tt c
      (lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem) := fun b => by
    rw [show lst (W b) (W b).regs (vq p) (BitVec.ofNat 64 (0x1001000 + o)) (W b).pstate (W b).mem = W b from
      congrFun e0.symm b]
    exact lr_of_vr (hW.r b)
  rw [e0]
  -- bl free
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 4))
  let R1 : Bool → RegFile := fun b => (W b).regs.write 30#5 r
  have pR1 : Pub R1 := pub_w' pW 30#5 _
  refine lstepP htl o (.bl off) (fun b => (W b).regs) R1 (vq p) (vq p) freeAddr (fun b => (W b).pstate)
    (fun b => (W b).pstate) (fun b => (W b).mem) hdec (by omega) h4 (by simp) rfl (fun _ _ => rfl) hnl
    (by rw [← e0]; exact hW.xi)
    (fun b => by rw [exec_bl]; simp only [lst]; rw [hoff, pc_add4 _ o rfl]) pR1 fun hX1 => ?_
  let T : Bool → State := fun b => lst (W b) (R1 b) (vq p) freeAddr (W b).pstate (W b).mem
  have hT : ∀ b, LR H E C env p (vs.getD 0 0) (s b) (Y b) (lblk a m ++ L2) O' Q' bb nn tt c (T b) :=
    fun b => lr_step' hz (hr0 b) hOx (F := fun _ => False) (fun _ h => h.elim)
      (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl ⟨_, rfl⟩
  have hr0' : ∀ b, (R1 b).read 0#5 = a := fun b => by
    show ((W b).regs.write 30#5 r).read 0#5 = a; rw [rwn _ _ (by decide)]; exact hx0 b
  have hrs' : r ∈ returnSites freeAddr := by
    show BitVec.ofNat 64 (0x1001000 + (o + 4)) ∈ _; rw [← Nat.add_assoc]; exact hrs
  have hrne : r ≠ freeAddr := fun e => by
    have : freeAddr ∉ returnSites freeAddr := by decide
    exact this (e ▸ hrs')
  have hsecL : ∀ L : Live, ∀ x, (drvSec p false).mem x → InLive (p.L ++ L) x ∨ env.others x :=
    fun L x hx => by
      rcases hx with ⟨y, hy, hq'⟩ | h'
      · exact Or.inl (Q850.Seal.inLive_l (hCx y hy x hq'))
      · exact Or.inr (hSc x h').1
  have hstk : ∀ b, StackOk p.stackLo heapStackNeed (T b) := fun b => by
    refine ⟨?_, ?_, fun x hx => lr_rw hz (hT b) (scr_belowV hz hx)⟩
    · show _ ≤ (vq p).toNat
      simp only [heapStackNeed, drvStackNeed] at *; omega
    · show (vq p).toNat ≤ _
      simp only [mainFrameSize] at *; omega
  -- the frame's bytes: `others`, not in the image, at or above `vq p`
  have hfr : ∀ c, c < 0xf0 → env.others (vq p + BitVec.ofNat 64 c) ∧ ¬ InImage (vq p + BitVec.ofNat 64 c) ∧
      (vq p).toNat ≤ (vq p + BitVec.ofNat 64 c).toNat := fun c hc => by
    have h1 := hSc _ (scr_vq hlo 0 c (by omega))
    rw [show vq p + BitVec.ofNat 64 0 = vq p from by simp] at h1
    refine ⟨h1.1, h1.2, ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega)]
    simp only [mainFrameSize] at h48
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have fin : ∀ U : Bool → State, XI (drvSec p false) U →
      (∀ b, HeapCallPost env (p.L ++ (lblk a m ++ L2)) p.stackLo (InRange a (8 * lcap m))
        (InRange a (8 * lcap m)) (T b) (U b) ∧
        H env (p.L ++ L2) p.R (bb + Q850.Seal.costP (lblk a m)) (nn + Q850.Seal.costC (lblk a m))
          (tt + Q850.Seal.costB (lblk a m)) (U b)) →
      (∀ b, EnvKept (T b) (U b)) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
    intro U hXU hp hek
    have hab := fun b => (hp b).1.1
    have hXb : ∀ x, InRange a (8 * lcap m) x → InLive (lblk a m) x := fun x hx => by
      by_cases hm : m = 0
      · subst hm; simp [lcap_zero, InRange] at hx; omega
      · exact ⟨(a, 8 * lcap m), by simp [lblk, hm], hx⟩
    have hk : ∀ b x, (env.others x ∧ ¬ InImage x ∧ (vq p).toNat ≤ x.toNat) ∨ InLive L2 x →
        (U b).mem.read8 x = (W b).mem.read8 x := fun b x hx => vkeep hz (hT b) rfl hXb (hp b).1 hx
    have hsp : ∀ b, (U b).sp = vq p := fun b => (hab b).2.2.1
    have hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
      fun b i h1 h2 => by
        rw [(hab b).2.2.2.1 i h1 h2]
        show ((W b).regs.write 30#5 r).read i = _
        exact rwn _ _ (fun e => by subst e; simp at h2)
    have hfr8 : ∀ b c, c < 0xf0 → (U b).mem.read8 (vq p + BitVec.ofNat 64 c) =
        (W b).mem.read8 (vq p + BitVec.ofNat 64 c) := fun b c hc => hk b _ (Or.inl (hfr c hc))
    have hfr64 : ∀ b (c : Nat), c + 8 ≤ 0xf0 →
        (U b).mem.read64 (vq p + BitVec.ofNat 64 c) = (W b).mem.read64 (vq p + BitVec.ofNat 64 c) :=
      fun b c h1 => read64_congr (P := fun x => ∃ i, i < 8 ∧ x = vq p + BitVec.ofNat 64 (c + i))
        (fun x ⟨i, hi, ea⟩ => ea ▸ hfr8 b (c + i) (by omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
    refine h U ⟨hXU, fun b => ?_, fun b => ?_, vsaved_frame hW.sv fun b c h1 h2 => hfr64 b c h2,
      fun b => ?_, fun b => ?_, fun b => (hcs b 29#5 (by decide) (by decide)).trans (hW.x29 b)⟩
      ⟨hcs, fun b c h1 _ => hfr8 b c h1, fun b x hx => hk b x (Or.inr hx)⟩
    · rw [(hab b).2.1]; show ((W b).regs.write 30#5 r).read 30#5 = _; rw [rws, Nat.add_assoc]
    · refine vr_of_lr (lr_call' hz (hT b) (fun x hx => scr_belowV hz hx)
        (fun x hx => Q850.Seal.inLive_l (hXb x hx)) (fun x hx hc => ?_) (hp b).1 (hp b).2
        (fun e he => (hT b).lx e (List.mem_append_right _ he)) (hek b)) (hsp b)
      have hl := hz.hH.live env _ _ _ _ _ (T b) (hT b).inv
      obtain ⟨e, he0, hea⟩ := hO' x hx
      have he : e ∈ p.L ++ (lblk a m ++ L2) := by
        rcases List.mem_append.1 he0 with he | he
        · exact List.mem_append_left _ he
        · exact List.mem_append_right _ (List.mem_append_right _ he)
      have hlv := (hl.2 e he).2 x hea
      rcases hc with h1 | h1 | h1 | h1 | h1
      · exact h1.1 ⟨e, he, hea⟩
      · exact hlv.2.2 (heapStatic_image h1)
      · exact hlv.2.1 (hSc x (scr_belowV hz (by simpa [T, lst] using h1))).1
      · exact hlv.2.2 (errno_image h1)
      · obtain ⟨f, hf, hfa⟩ := hXb x h1
        rcases List.mem_append.1 he0 with he | he
        · exact ((hT b).lx f (List.mem_append_left _ hf) x hfa).1 ⟨e, he, hea⟩
        · exact lblk_disj hz (hT b) (hXb x h1) e he hea
    · rw [← hW.slotv b]
      simp only [mainFrameSize] at h48
      have hs1 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by rw [BitVec.toNat_add]; simp; omega
      refine read64_congr (P := slot p) (fun x hx => hk b x (Or.inl ?_)) _ (fun i hi => by
        have hs2 : (p.sp + 0x70#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x70 + i := by
          rw [BitVec.toNat_add, hs1]; simp; omega
        unfold slot InRange; rw [hs1, hs2]; omega)
      rcases lp_facts hz (Lx := []) (ca := 0) (cn := 0) (Or.inr (Or.inr hx)) with h1 | ⟨e, he, -⟩
      · exact ⟨h1.1, h1.2.1, by omega⟩
      · simp at he
    · rw [← hW.kindm b]
      exact read32_congr (P := fun x => ∃ i, i < 4 ∧ x = vq p + BitVec.ofNat 64 (68 + i))
        (fun x ⟨i, hi, ea⟩ => ea ▸ hfr8 b (68 + i) (by omega)) _
        (fun i hi => ⟨i, hi, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)
  by_cases hm : m = 0
  · have ha0 : a = 0#64 := ha hm
    subst hm
    have hL : lblk a 0 = [] := by simp [lblk]
    have hc0 : Q850.Seal.costP (lblk a 0) = 0 ∧ Q850.Seal.costC (lblk a 0) = 0 ∧
        Q850.Seal.costB (lblk a 0) = 0 := by simp [hL, Q850.Seal.costP, Q850.Seal.costC, Q850.Seal.costB]
    refine xfree_null hz.hH htl env (p.L ++ (lblk a 0 ++ L2)) p.R bb nn tt p.stackLo hX1
      (afterClosed_drvSec p) (fun _ => rfl) (fun _ => vq_al hal hsp0) r (fun b => rws _ _ _) hrs' hrne
      (fun b => (hr0' b).trans ha0) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_belowV hz hx)).1) (fun x hx => Or.inr (scr_belowV hz hx)) ?_
    intro U hXU hp hek
    refine fin U hXU (fun b => ⟨gr_post_mono (hp b).1 fun x hx => hx.elim, ?_⟩) (fun b => (hek b).1)
    have := (hp b).2
    rw [hL, List.nil_append] at this
    rw [hc0.1, hc0.2.1, hc0.2.2]
    simpa using this
  · obtain ⟨hL, hcP, hcC, hcB⟩ := lblk_cost a m hm
    refine xfree hz.hH htl env (p.L ++ (lblk a m ++ L2)) p.R bb nn tt p.L.length p.stackLo
      (a, 8 * lcap m) hX1 (afterClosed_drvSec p) (fun _ => rfl) (fun _ => vq_al hal hsp0) r
      (fun b => rws _ _ _) hrs' hrne (by rw [hL]; simp [blockAt]) hr0'
      (fun x hx hs' => ?_) (fun b => (hT b).inv) (hsecL _) hstk
      (fun b x hx => (hSc x (scr_belowV hz hx)).1) (fun x hx => Or.inr (scr_belowV hz hx)) ?_
    · have hb := (hr0 false).lx (a, 8 * lcap m) (by rw [hL]; simp) x hx
      rcases hs' with ⟨y, hy, hq'⟩ | h'
      · exact hb.1 (hCx y hy x hq')
      · exact hb.2.1 (hSc x h').1
    intro U hXU hp hek
    refine fin U hXU (fun b => ⟨(hp b).1, ?_⟩) (fun b => (hek b).1)
    have h2 := (hp b).2
    rw [hL, ← List.append_assoc, show p.L ++ [(a, 8 * lcap m)] = p.L ++ [(a, 8 * lcap m)] from rfl,
      show p.L ++ [(a, 8 * lcap m)] ++ L2 = p.L ++ [(a, 8 * lcap m)] ++ L2 from rfl, eraseIdx_mid] at h2
    rw [hcP, hcC, hcB]
    exact h2

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX6
/-!
# q850 Task B (VecX6): steps for the frees and the writes

* `fsub1`, `exec_subs1`, `fsub1_z`: `subs xd, xd, #1`.
* `exec_ldrPost`, **`vLp`**: `ldr xd, [xn], #off` under `VAt` (any secrets/queue), common address and value.
* `vfs_mem`: `VFS` at a new pc from `VAt` with memory unchanged.
* `vfs_fr64`, `vfs_u64`: reads of the frame and of a block left agree with `W0`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem awc1 (x : BitVec 64) : AddWithCarry64 x (~~~1#64) true = (x - 1#64, fsub1 x) := by
  refine Prod.ext ?_ rfl
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem eas1 (x : BitVec 64) : evalAddSub .W64 .SUBS x 1#64 = (x - 1#64, some (fsub1 x)) := by
  show (match AddWithCarry64 x (~~~1#64) true with | (r, ps) => (r, some ps)) = _
  rw [awc1]

theorem exec_subs1 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr d) 1#12 false) s
      = { s with regs := s.regs.write d (s.regs.read d - 1#64), pstate := fsub1 (s.regs.read d), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, CpuState.setPState, hd, eas1]

theorem fsub1_z (x : BitVec 64) : (fsub1 x).z = decide (x - 1#64 = 0#64) := by
  have h := congrArg (fun q => q.1) (awc1 x)
  simp only at h
  unfold fsub1 AddWithCarry64 at *
  rw [← h]
  rfl
theorem exec_ldrPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d (s.mem.read64 (s.regs.read n)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

/-- `ldr xd, [xn], #off` under `VAt`: common address `a` and value `v`. -/
theorem vLp (hz : VEnv k H E C env p s Y kind vs j) {si : Nat} {S : Secrets} {Lx O' : Live}
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {T : Bool → State} {St : Bool → State → Prop}
    {Q : (Bool → State) → Prop} (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off a v : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hnl : NLo o) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hd29 : d ≠ 29#5) (hn29 : n ≠ 29#5)
    (hW : VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + o)) Lx O' Q' bb nn tt c T)
    (ha : ∀ b, (T b).regs.read n = a) (hr : ∀ b, (T b).mem.canRead a 8 = true)
    (hv : ∀ b, (T b).mem.read64 a = v)
    (h : ∀ V, VAt H E C env p si kind s Y S (BitVec.ofNat 64 (0x1001000 + (o + 4))) Lx O' Q' bb nn tt c V →
      (∀ b, (V b).regs = ((T b).regs.write n (a + off)).write d v) → (∀ b, (V b).mem = (T b).mem) →
      TReach k St V Q) :
    TReach k St T Q := by
  let Rf : Bool → RegFile := fun b => ((T b).regs.write n (a + off)).write d v
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead a 8]
    (fun b _ => { T b with regs := Rf b, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) hdec rfl ho h4 (by simp)
    hW.xi.good hW.pc
    (fun b => not_stop htl (hW.xi.good b).2.1 (by rw [hW.pc b]; exact hnl.1) (by rw [hW.pc b]; exact hnl.2))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrPost _ _ _ _ hd hn (by rw [ha b]; exact hr b), ha b, hv b, hW.pc b]
  · have := eff_ldr (T b) { T b with regs := Rf b, pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }
      .W64 .X64 (.gpr d) (.PostIndex (.gpr n) off) a (hW.xi.good b).2.2
      (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, hn, ha b])
      (by simp [evalAddrMode, CpuState.readReg64, hn, ha b]) (hr b)
    simpa [MemWidth.bytes] using this
  have hX := xi_regs' hW.xi Rf (BitVec.ofNat 64 (0x1001000 + o) + 4#64) (fun i hi => by
    simp only [Rf]
    by_cases hid : i = d
    · subst hid; rw [rws, rws]
    · rw [rwn _ _ hid, rwn _ _ hid]
      by_cases hin : i = n
      · subst hin; rw [rws, rws]
      · rw [rwn _ _ hin, rwn _ _ hin]; exact hW.xi.low.1 i hi)
  have hV := vat_regs hz hW Rf _ (fun b => (T b).pstate) hX (fun b => by
    simp only [Rf]; rw [rwn _ _ (Ne.symm hd29), rwn _ _ (Ne.symm hn29)])
  exact h _ (vat_pc hV (pc4 o)) (fun _ => rfl) (fun _ => rfl)

theorem vfs_mem {ads ios : List Nat} {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)}
    {U' : List (BitVec 64 × Nat)} {pc pc' : BitVec 64} {W0 W V : Bool → State}
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 U' pc W0 W)
    (hV : VAt H E C env p (vs.getD 0 0) kind s Y (secU p U') pc'
      (lsts adl iol ads ios ++ oBlks U' ++ N) (p.O ++ N) Q2
      (p.b - Q850.Seal.costP (lsts adl iol ads ios ++ oBlks U') - firstOf N * errFirstPhys)
      (p.n - Q850.Seal.costC (lsts adl iol ads ios ++ oBlks U') - firstOf N * errFirstCount)
      (p.t - Q850.Seal.costB (lsts adl iol ads ios ++ oBlks U') - firstOf N * errFirstBytes)
      (vs.getD 1 0 + ads.sum + ios.sum + (if kind = 2 then vs.getD 2 0 else 0)) V)
    (hm : ∀ b, (V b).mem = (W b).mem) :
    VFS H E C env p s Y kind vs ads ios adl iol N Q2 U' pc' W0 V :=
  ⟨hV, hW.cp, hW.cn, hW.ct, hW.nO, hW.nne, fun b a ha => by rw [hm b]; exact hW.km b a ha⟩

theorem vfs_fr64 {ads ios : List Nat} {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)}
    {U' : List (BitVec 64 × Nat)} {pc : BitVec 64} {W0 W : Bool → State}
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 U' pc W0 W) (b : Bool) (cc : Nat) (hc : cc + 8 ≤ 0xf0) :
    (W b).mem.read64 (vq p + BitVec.ofNat 64 cc) = (W0 b).mem.read64 (vq p + BitVec.ofNat 64 cc) :=
  read64_congr (P := VFr p) (fun a ha => hW.km b a (Or.inl ha)) _ (fun i hi =>
    ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

theorem vfs_fr32 {ads ios : List Nat} {adl iol : BitVec 64} {N : Live} {Q2 : List (BitVec 32)}
    {U' : List (BitVec 64 × Nat)} {pc : BitVec 64} {W0 W : Bool → State}
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 U' pc W0 W) (b : Bool) (cc : Nat) (hc : cc + 4 ≤ 0xf0) :
    (W b).mem.read32 (vq p + BitVec.ofNat 64 cc) = (W0 b).mem.read32 (vq p + BitVec.ofNat 64 cc) :=
  read32_congr (P := VFr p) (fun a ha => hW.km b a (Or.inl ha)) _ (fun i hi =>
    ⟨cc + i, Or.inl (by omega), by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)

theorem vfs_u64 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {N : Live}
    {Q2 : List (BitVec 32)} {U' : List (BitVec 64 × Nat)} {pc : BitVec 64} {W0 W : Bool → State}
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 U' pc W0 W) (b : Bool) {e : BitVec 64 × Nat}
    (he : e ∈ U') (q : Nat) (hq : q + 8 ≤ e.2) :
    (W b).mem.read64 (e.1 + BitVec.ofNat 64 q) = (W0 b).mem.read64 (e.1 + BitVec.ofNat 64 q) := by
  have hr := lr_of_vr (hW.va.r b)
  obtain ⟨hbb, -, hin, -⟩ := ur_in2 hz hr he
  have hb := Q850.Seal.blk_bnd0 hbb
  refine read64_congr (P := fun a => InLive (lsts adl iol ads ios ++ oBlks U') a)
    (fun a ha => hW.km b a (Or.inr ha)) _ (fun i hi => hin _ ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ir_self (by omega) (by omega)

theorem vfs_cr (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {N : Live}
    {Q2 : List (BitVec 32)} {U' : List (BitVec 64 × Nat)} {pc : BitVec 64} {W0 W : Bool → State}
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 U' pc W0 W) (b : Bool) {e : BitVec 64 × Nat}
    (he : e ∈ U') (q n : Nat) (hq : q + n ≤ e.2) :
    (W b).mem.canRead (e.1 + BitVec.ofNat 64 q) n = true := by
  have hr := lr_of_vr (hW.va.r b)
  obtain ⟨hbb, -, hin, -⟩ := ur_in2 hz hr he
  have hb := Q850.Seal.blk_bnd0 hbb
  have hl := hz.hH.live env _ _ _ _ _ (W b) hr.inv
  refine canRead_rw fun i hi => ?_
  obtain ⟨f, hf, hfa⟩ := hin (e.1 + BitVec.ofNat 64 q + BitVec.ofNat 64 i) (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ir_self (by omega) (by omega))
  exact ((hl.2 f (List.mem_append_right _ (List.mem_append_left _ hf))).2 _ hfa).1

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX7
/-!
# q850 Task B (VecX7): the io frees' loop (`0x1003538`-`0x1003558`), one iteration

* `uPre`, `ioF i` (the io blocks from entry `i`), `uSec_pre`, `ioF_succ`, `ioF_len`.
* `vio_mid` (`0x1003538`: `ldr x0, [x19], #24`, free the input block, `subs x23`, `b.eq`).
* `vio_head` (`0x1003548`: `ldur w8, [x29, #-0x3c]` (`!ip`), `cbz`, free the output block, `b`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem uSec_pre (nl : Nat) (ads ios : List Nat) (ip : Bool) (nb aa ia : BitVec 64)
    (abs ibs obs : List (BitVec 64)) :
    uSec nl ads ios ip nb aa ia abs ibs obs = uPre nl ads ios nb aa ia abs ++ ioF ip ibs obs ios 0 := by
  simp [uSec, uPre, ioF]

theorem ioF_succ {ip : Bool} {ibs obs : List (BitVec 64)} {ios : List Nat}
    (h1 : ibs.length = ios.length) (h2 : obs.length = ios.length) {i : Nat} (hi : i < ios.length) :
    ioF ip ibs obs ios i = (ibs[i]'(by omega), ios[i]) ::
      ((if ip then [] else [(obs[i]'(by omega), ios[i])]) ++ ioF ip ibs obs ios (i + 1)) := by
  unfold ioF
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  cases ip <;> simp [List.getElem_zip]

theorem ioF_len {ip : Bool} {ibs obs : List (BitVec 64)} {ios : List Nat}
    (h1 : ibs.length = ios.length) (h2 : obs.length = ios.length) : ioF ip ibs obs ios ios.length = [] := by
  unfold ioF
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  rfl

theorem fcIn : Q850.Seal.FreeCode 0x253c 0x2c5c#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem fcOut : Q850.Seal.FreeCode 0x2554 0x2c44#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem ofNat_pred (m : Nat) (h : 1 ≤ m) : BitVec.ofNat 64 m - 1#64 = BitVec.ofNat 64 (m - 1) := by
  rw [show m = (m - 1) + 1 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

/-- **`0x1003538`**: free entry `i`'s input block; `subs x23`; `b.eq` to the ad frees or the next head. -/
theorem vio_mid (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (hn48 : 8 * ios.length ≤ 2 ^ 48) {i : Nat} (hi : i < ios.length)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2
      (uPre (vs.getD 1 0) ads ios nb aa ia abs ++ [(ibs[i]'(by have := (hloc false).libs; omega), ios[i])] ++
        ioF ip ibs obs ios (i + 1)) (BitVec.ofNat 64 (0x1001000 + 0x2538)) W0 W)
    (h19 : ∀ b, (W b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * i + 8))
    (h23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 (ios.length - i))
    (h20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length)
    (hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs)
        (BitVec.ofNat 64 (0x1001000 + 0x255c)) W0 V →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (hnext : ∀ V, i + 1 < ios.length →
      VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs ++
        ioF ip ibs obs ios (i + 1)) (BitVec.ofNat 64 (0x1001000 + 0x2548)) W0 V →
      (∀ b, (V b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * (i + 1) + 8)) →
      (∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 (ios.length - (i + 1))) →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hl := hloc false
  have hli := hl.libs
  have hmI : (ia, 24 * ios.length) ∈ uPre (vs.getD 1 0) ads ios nb aa ia abs ++
      [(ibs[i]'(by omega), ios[i])] ++ ioF ip ibs obs ios (i + 1) := by simp [uPre]
  have hin : (ibs[i]'(by omega), ios[i]) ∈ ibs.zip ios := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  -- ldr x0, [x19], #24
  refine vLp hz htl 0x2538 0#5 19#5 0x18#64 (ia + BitVec.ofNat 64 (24 * i + 8)) (ibs[i]'(by omega)) rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2538 (by decide) (by decide)) rfl rfl (by decide) (by decide)
    hW.va h19 (fun b => vfs_cr hz hW b hmI _ 8 (by simp; omega))
    (fun b => (vfs_u64 hz hW b hmI _ (by simp; omega)).trans ((hloc b).iEnt i hi).2.1) fun V1 hV1 r1 m1 => ?_
  have hW1 := vfs_mem hW hV1 m1
  -- bl OPENSSL_free (input block)
  refine vfs_free hz (A' := uPre (vs.getD 1 0) ads ios nb aa ia abs) (B' := ioF ip ibs obs ios (i + 1))
    (u := ibs[i]'(by omega)) (m := ios[i]) fcIn hW1 (fun b => by rw [r1 b, rws])
    (fun b => (hloc b).pre _ (List.mem_append_right _ (List.mem_append_left _ hin))) fun V2 hW2 k2 => ?_
  have k2' : ∀ b (r : BitVec 5), r = 19#5 ∨ r = 20#5 ∨ r = 23#5 → (V2 b).regs.read r = (V1 b).regs.read r :=
    fun b r hr => by rcases hr with rfl | rfl | rfl <;> exact k2 b _ (by decide) (by decide)
  have x19 : ∀ b, (V2 b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * (i + 1) + 8) := fun b => by
    rw [k2' b _ (Or.inl rfl), r1 b, rwn _ _ (by decide), rws]
    rw [BitVec.add_assoc, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
    congr 2
  have x23 : ∀ b, (V2 b).regs.read 23#5 = BitVec.ofNat 64 (ios.length - i) := fun b => by
    rw [k2' b _ (Or.inr (Or.inr rfl)), r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h23 b]
  have x20 : ∀ b, (V2 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := fun b => by
    rw [k2' b _ (Or.inr (Or.inl rfl)), r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h20 b]
  -- subs x23, x23, #1
  refine vR hz htl 0x2540 (.addSubImm .W64 .SUBS (.gpr 23#5) (.gpr 23#5) 1#12 false)
    (fun b => (V2 b).regs.write 23#5 (BitVec.ofNat 64 (ios.length - i) - 1#64))
    (BitVec.ofNat 64 (0x1001000 + (0x2540 + 4))) (fun _ => fsub1 (BitVec.ofNat 64 (ios.length - i)))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2540 (by decide) (by decide))
    hW2.va (fun b => by rw [exec_subs1 _ _ rfl, x23 b, hW2.va.pc b]; rfl)
    (fun r hr => by
      by_cases hr23 : r = 23#5
      · subst hr23; rw [rws, rws]
      · rw [rwn _ _ hr23, rwn _ _ hr23]; exact hW2.va.xi.low.1 r hr) (fun _ => rfl)
    (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 p3 => ?_
  have hW3 := vfs_mem hW2 hV3 m3
  have e23 : BitVec.ofNat 64 (ios.length - i) - 1#64 = BitVec.ofNat 64 (ios.length - (i + 1)) := by
    rw [ofNat_pred _ (by omega)]; congr 1
  -- b.eq 0x100355c
  have hz1 : ConditionHolds .EQ (fsub1 (BitVec.ofNat 64 (ios.length - i))) = decide (i + 1 = ios.length) := by
    show (fsub1 _).z = _
    rw [fsub1_z, e23]
    by_cases hh : i + 1 = ios.length
    · rw [decide_eq_true hh, decide_eq_true]; rw [show ios.length - (i + 1) = 0 by omega]
    · rw [decide_eq_false hh, decide_eq_false]
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
  by_cases hend : i + 1 = ios.length
  · refine vR hz htl 0x2544 (.bCond .EQ 0x18#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x255c)) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2544 (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3 b, hz1, decide_eq_true hend, hV3.pc b]; rfl)
      (fun r hr => hV3.xi.low.1 r hr) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    have hW4 := vfs_mem hW3 hV4 m4
    rw [hend, ioF_len hli hl.lobs, List.append_nil] at hW4
    exact hdone V4 hW4 fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), x20 b]
  · refine vR hz htl 0x2544 (.bCond .EQ 0x18#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2548)) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2544 (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3 b, hz1, decide_eq_false hend, hV3.pc b]; rfl)
      (fun r hr => hV3.xi.low.1 r hr) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    exact hnext V4 (by omega) (vfs_mem hW3 hV4 m4)
      (fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), x19 b])
      (fun b => by rw [r4 b, r3 b, rws, e23])
      (fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), x20 b])

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX8
/-!
# q850 Task B (VecX8): the io frees: `vio_head` (`0x1003548`), `vio_loop`, `vio_all` (from `0x1003528`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem addr_m8 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 (x + 8) + 0xfffffffffffffff8#64 = a + BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : BitVec 64) = 0#64 from by decide, BitVec.add_zero]

/-- **`0x1003548`**: `!ip` test, free entry `i`'s output block unless in place, to `vio_mid`. -/
theorem vio_head (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (hn48 : 8 * ios.length ≤ 2 ^ 48) {i : Nat} (hi : i < ios.length)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2
      (uPre (vs.getD 1 0) ads ios nb aa ia abs ++ ioF ip ibs obs ios i) (BitVec.ofNat 64 (0x1001000 + 0x2548)) W0 W)
    (h19 : ∀ b, (W b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * i + 8))
    (h23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 (ios.length - i))
    (h20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length)
    (hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs)
        (BitVec.ofNat 64 (0x1001000 + 0x255c)) W0 V →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (hnext : ∀ V, i + 1 < ios.length →
      VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs ++
        ioF ip ibs obs ios (i + 1)) (BitVec.ofNat 64 (0x1001000 + 0x2548)) W0 V →
      (∀ b, (V b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * (i + 1) + 8)) →
      (∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 (ios.length - (i + 1))) →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hl := hloc false
  have hli := hl.libs
  have hlo := hl.lobs
  have hS := ioF_succ (ip := ip) hli hlo hi
  have hV0 := hW.va
  -- ldur w8, [x29, #-0x3c]
  refine vL hz htl 0x2548 .W32 .W32 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc4#64)
    (vq p + BitVec.ofNat 64 0x54) (if ip then 0#64 else 1#64) rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2548 (by decide) (by decide)) rfl (by decide) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV0.x29 b) b 0x54 _ (by decide))
    (fun b => canRead_rw fun q hq => vfrw hz hV0 b 0x54 (by decide) q (by
      have : MemWidth.W32.bytes = 4 := rfl; omega))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [vfs_fr32 hW b 0x54 (by omega), (hloc b).ipm]
      cases ip <;> decide)
    fun V1 hV1 r1 m1 => ?_
  have hx8 : ∀ b, (V1 b).regs.read 8#5 = if ip then 0#64 else 1#64 := fun b => by rw [r1 b, rws]
  have k1 : ∀ b (r : BitVec 5), r ≠ 8#5 → (V1 b).regs.read r = (W b).regs.read r := fun b r hr => by
    rw [r1 b, rwn _ _ hr]
  have hW1 := vfs_mem hW hV1 m1
  cases ip
  · -- cbz w8 (not taken)
    refine vR hz htl 0x254c (.cbz .W32 false (.gpr 8#5) 0xffffffffffffffec#64) (fun b => (V1 b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x254c + 4))) (fun b => (V1 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x254c (by decide) (by decide)) hV1
      (fun b => by
        rw [exec_cbz32, hV1.pc b, rdw32 _ _ rfl, hx8 b]; rfl)
      (fun r hr => hV1.xi.low.1 r hr) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V2 hV2 r2 m2 _ => ?_
    have hW2 := vfs_mem hW1 hV2 m2
    have hmI : (ia, 24 * ios.length) ∈ uPre (vs.getD 1 0) ads ios nb aa ia abs ++ ioF false ibs obs ios i := by
      simp [uPre]
    have hx19 : ∀ b, (V2 b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * i + 8) := fun b => by
      rw [r2 b, k1 b _ (by decide), h19 b]
    -- ldur x0, [x19, #-8]
    refine vL hz htl 0x2550 .W64 .X64 0#5 (.UnscaledOffset (.gpr 19#5) 0xfffffffffffffff8#64)
      (ia + BitVec.ofNat 64 (24 * i)) (obs[i]'(by omega)) rfl (by decide) (by decide)
      (Q850.Seal.nl_29 0x2550 (by decide) (by decide)) rfl (by decide) hV2
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((19#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false, hx19 b]
        rw [addr_m8])
      (fun b => vfs_cr hz hW2 b hmI _ 8 (by simp; omega))
      (fun b => by
        simp only [ldVal, Mem.readSized]
        rw [vfs_u64 hz hW2 b hmI _ (by simp; omega), ((hloc b).iEnt i hi).1])
      fun V3 hV3 r3 m3 => ?_
    have hW3 := vfs_mem hW2 hV3 m3
    rw [hS] at hW3
    have e3 : uPre (vs.getD 1 0) ads ios nb aa ia abs ++ (ibs[i]'(by omega), ios[i]) ::
        ((if false = true then [] else [(obs[i]'(by omega), ios[i])]) ++ ioF false ibs obs ios (i + 1)) =
        (uPre (vs.getD 1 0) ads ios nb aa ia abs ++ [(ibs[i]'(by omega), ios[i])]) ++
          [(obs[i]'(by omega), ios[i])] ++ ioF false ibs obs ios (i + 1) := by simp
    rw [e3] at hW3
    have hin : (obs[i]'(by omega), ios[i]) ∈ obs.zip ios := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
    -- bl OPENSSL_free (output block)
    refine vfs_free hz (A' := uPre (vs.getD 1 0) ads ios nb aa ia abs ++ [(ibs[i]'(by omega), ios[i])])
      (B' := ioF false ibs obs ios (i + 1)) (u := obs[i]'(by omega)) (m := ios[i]) fcOut hW3
      (fun b => by rw [r3 b, rws])
      (fun b => (hloc b).pre _ (List.mem_append_right _ (List.mem_append_right _ (show _ ∈ (if false = true then [] else obs.zip ios) from hin))))
      fun V4 hW4 k4 => ?_
    -- b 0x1003538
    refine vR hz htl 0x2558 (.b 0xffffffffffffffe0#64) (fun b => (V4 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2538)) (fun b => (V4 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2558 (by decide) (by decide)) hW4.va
      (fun b => by rw [Q786.exec_b, hW4.va.pc b]; rfl)
      (fun r hr => hW4.va.xi.low.1 r hr) (fun hf => absurd trivial hf) (fun _ => rfl) fun V5 hV5 r5 m5 _ => ?_
    have kk : ∀ b (r : BitVec 5), (r = 19#5 ∨ r = 20#5 ∨ r = 23#5) → (V5 b).regs.read r = (W b).regs.read r :=
      fun b r hr => by
        rw [r5 b, k4 b r (by rcases hr with rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl <;> decide),
          r3 b, rwn _ _ (by rcases hr with rfl | rfl | rfl <;> decide), r2 b,
          k1 b r (by rcases hr with rfl | rfl | rfl <;> decide)]
    exact vio_mid hz hloc hn48 hi (vfs_mem hW4 hV5 m5) (fun b => (kk b _ (Or.inl rfl)).trans (h19 b))
      (fun b => (kk b _ (Or.inr (Or.inr rfl))).trans (h23 b)) (fun b => (kk b _ (Or.inr (Or.inl rfl))).trans (h20 b))
      hdone hnext
  · -- cbz w8 (taken)
    refine vR hz htl 0x254c (.cbz .W32 false (.gpr 8#5) 0xffffffffffffffec#64) (fun b => (V1 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2538)) (fun b => (V1 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x254c (by decide) (by decide)) hV1
      (fun b => by
        rw [exec_cbz32, hV1.pc b, rdw32 _ _ rfl, hx8 b]; rfl)
      (fun r hr => hV1.xi.low.1 r hr) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V2 hV2 r2 m2 _ => ?_
    have hW2 := vfs_mem hW1 hV2 m2
    rw [hS] at hW2
    have e2 : uPre (vs.getD 1 0) ads ios nb aa ia abs ++ (ibs[i]'(by omega), ios[i]) ::
        ((if true = true then [] else [(obs[i]'(by omega), ios[i])]) ++ ioF true ibs obs ios (i + 1)) =
        uPre (vs.getD 1 0) ads ios nb aa ia abs ++ [(ibs[i]'(by omega), ios[i])] ++ ioF true ibs obs ios (i + 1) := by
      simp
    rw [e2] at hW2
    exact vio_mid hz hloc hn48 hi hW2 (fun b => by rw [r2 b, k1 b _ (by decide), h19 b])
      (fun b => by rw [r2 b, k1 b _ (by decide), h23 b]) (fun b => by rw [r2 b, k1 b _ (by decide), h20 b])
      hdone hnext

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX9
/-!
# q850 Task B (VecX9): the ad frees' loop (`0x1003568`-`0x1003574`)

* `adF i`: nonce, ad array, ad chunks from `i`, io array; `adF_succ`, `adF_len`.
* `vad_loop`: from `0x1003568` with `i < |ads|` entries left (`ldr x0, [x19], #16`, free, `subs x20`, `b.ne`)
  to `0x1003578` with `adF |ads|`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem adF_zero (nl : Nat) (ads ios : List Nat) (nb aa ia : BitVec 64) (abs : List (BitVec 64)) :
    adF nl ads ios nb aa ia abs 0 = uPre nl ads ios nb aa ia abs := rfl

theorem adF_succ {nl : Nat} {ads ios : List Nat} {nb aa ia : BitVec 64} {abs : List (BitVec 64)}
    (h1 : abs.length = ads.length) {i : Nat} (hi : i < ads.length) :
    adF nl ads ios nb aa ia abs i = [(nb, nl), (aa, 16 * ads.length)] ++ [(abs[i]'(by omega), ads[i])] ++
      ((abs.zip ads).drop (i + 1) ++ [(ia, 24 * ios.length)]) := by
  unfold adF
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem_zip]

theorem adF_len {nl : Nat} {ads ios : List Nat} {nb aa ia : BitVec 64} {abs : List (BitVec 64)}
    (h1 : abs.length = ads.length) :
    adF nl ads ios nb aa ia abs ads.length = [(nb, nl), (aa, 16 * ads.length)] ++ [(ia, 24 * ios.length)] := by
  unfold adF
  rw [List.drop_eq_nil_of_le (by simp; omega)]
  simp

theorem fcAd : Q850.Seal.FreeCode 0x256c 0x2c2c#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

theorem vad_iter (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (hn48 : 8 * ads.length ≤ 2 ^ 48) {i : Nat} (hi : i < ads.length)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 (adF (vs.getD 1 0) ads ios nb aa ia abs i)
        (BitVec.ofNat 64 (0x1001000 + 0x2568)) W0 W)
    (h19 : ∀ b, (W b).regs.read 19#5 = aa + BitVec.ofNat 64 (16 * i))
    (h20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 (ads.length - i))
    (h21 : ∀ b, (W b).regs.read 21#5 = aa)
    (hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2
        ([(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ [(ia, 24 * ios.length)])
        (BitVec.ofNat 64 (0x1001000 + 0x2578)) W0 V →
      (∀ b, (V b).regs.read 21#5 = aa) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s))
    (hnext : ∀ V, i + 1 < ads.length →
      VFS H E C env p s Y kind vs ads ios adl iol N Q2 (adF (vs.getD 1 0) ads ios nb aa ia abs (i + 1))
        (BitVec.ofNat 64 (0x1001000 + 0x2568)) W0 V →
      (∀ b, (V b).regs.read 19#5 = aa + BitVec.ofNat 64 (16 * (i + 1))) →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 (ads.length - (i + 1))) →
      (∀ b, (V b).regs.read 21#5 = aa) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hla := (hloc false).labs
  have hmA : (aa, 16 * ads.length) ∈ adF (vs.getD 1 0) ads ios nb aa ia abs i := by simp [adF]
  have hin : (abs[i]'(by omega), ads[i]) ∈ abs.zip ads := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  -- ldr x0, [x19], #16
  refine vLp hz htl 0x2568 0#5 19#5 0x10#64 (aa + BitVec.ofNat 64 (16 * i)) (abs[i]'(by omega)) rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2568 (by decide) (by decide)) rfl rfl (by decide) (by decide)
    hW.va h19 (fun b => vfs_cr hz hW b hmA _ 8 (by simp; omega))
    (fun b => (vfs_u64 hz hW b hmA _ (by simp; omega)).trans ((hloc b).aEnt i hi).1) fun V1 hV1 r1 m1 => ?_
  have hW1 := vfs_mem hW hV1 m1
  rw [adF_succ hla hi] at hW1
  -- bl OPENSSL_free
  refine vfs_free hz (A' := [(nb, vs.getD 1 0), (aa, 16 * ads.length)])
    (B' := (abs.zip ads).drop (i + 1) ++ [(ia, 24 * ios.length)]) (u := abs[i]'(by omega)) (m := ads[i])
    fcAd hW1 (fun b => by rw [r1 b, rws])
    (fun b => (hloc b).pre _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hin))))) fun V2 hW2 k2 => ?_
  have x19 : ∀ b, (V2 b).regs.read 19#5 = aa + BitVec.ofNat 64 (16 * (i + 1)) := fun b => by
    rw [k2 b _ (by decide) (by decide), r1 b, rwn _ _ (by decide), rws, BitVec.add_assoc,
      show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    congr 2
  have x20 : ∀ b, (V2 b).regs.read 20#5 = BitVec.ofNat 64 (ads.length - i) := fun b => by
    rw [k2 b _ (by decide) (by decide), r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h20 b]
  have x21 : ∀ b, (V2 b).regs.read 21#5 = aa := fun b => by
    rw [k2 b _ (by decide) (by decide), r1 b, rwn _ _ (by decide), rwn _ _ (by decide), h21 b]
  -- subs x20, x20, #1
  refine vR hz htl 0x2570 (.addSubImm .W64 .SUBS (.gpr 20#5) (.gpr 20#5) 1#12 false)
    (fun b => (V2 b).regs.write 20#5 (BitVec.ofNat 64 (ads.length - i) - 1#64))
    (BitVec.ofNat 64 (0x1001000 + (0x2570 + 4))) (fun _ => fsub1 (BitVec.ofNat 64 (ads.length - i)))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2570 (by decide) (by decide))
    hW2.va (fun b => by rw [exec_subs1 _ _ rfl, x20 b, hW2.va.pc b]; rfl)
    (fun q hq => by
      by_cases hq20 : q = 20#5
      · subst hq20; rw [rws, rws]
      · rw [rwn _ _ hq20, rwn _ _ hq20]; exact hW2.va.xi.low.1 q hq) (fun _ => rfl)
    (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 p3 => ?_
  have hW3 := vfs_mem hW2 hV3 m3
  have e20 : BitVec.ofNat 64 (ads.length - i) - 1#64 = BitVec.ofNat 64 (ads.length - (i + 1)) := by
    rw [ofNat_pred _ (by omega)]; congr 1
  have hz1 : ConditionHolds .NE (fsub1 (BitVec.ofNat 64 (ads.length - i))) = decide (i + 1 ≠ ads.length) := by
    show (!(fsub1 _).z) = _
    rw [fsub1_z, e20]
    by_cases hh : i + 1 = ads.length
    · rw [show ads.length - (i + 1) = 0 by omega]; simp [hh]
    · have : BitVec.ofNat 64 (ads.length - (i + 1)) ≠ 0#64 := by
        intro h0
        have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      simp [hh, this]
  have eA : [(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ ((abs.zip ads).drop (i + 1) ++ [(ia, 24 * ios.length)]) =
      adF (vs.getD 1 0) ads ios nb aa ia abs (i + 1) := by
    unfold adF; simp only [List.append_assoc]
  rw [eA] at hW3
  by_cases hend : i + 1 = ads.length
  · refine vR hz htl 0x2574 (.bCond .NE 0xfffffffffffffff4#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2578)) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2574 (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3 b, hz1, decide_eq_false (by omega), hV3.pc b]; rfl)
      (fun q hq => hV3.xi.low.1 q hq) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    have hW4 := vfs_mem hW3 hV4 m4
    rw [hend, adF_len hla] at hW4
    exact hdone V4 hW4 fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), x21 b]
  · refine vR hz htl 0x2574 (.bCond .NE 0xfffffffffffffff4#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2568)) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2574 (by decide) (by decide)) hV3
      (fun b => by rw [exec_bcond', p3 b, hz1, decide_eq_true hend, hV3.pc b]; rfl)
      (fun q hq => hV3.xi.low.1 q hq) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    exact hnext V4 (by omega) (vfs_mem hW3 hV4 m4)
      (fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), x19 b])
      (fun b => by rw [r4 b, r3 b, rws, e20])
      (fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), x21 b])

theorem vad_loop (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (hn48 : 8 * ads.length ≤ 2 ^ 48)
    (hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2
        ([(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ [(ia, 24 * ios.length)])
        (BitVec.ofNat 64 (0x1001000 + 0x2578)) W0 V →
      (∀ b, (V b).regs.read 21#5 = aa) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    ∀ r i (W : Bool → State), ads.length - i = r + 1 →
      VFS H E C env p s Y kind vs ads ios adl iol N Q2 (adF (vs.getD 1 0) ads ios nb aa ia abs i)
        (BitVec.ofNat 64 (0x1001000 + 0x2568)) W0 W →
      (∀ b, (W b).regs.read 19#5 = aa + BitVec.ofNat 64 (16 * i)) →
      (∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 (ads.length - i)) →
      (∀ b, (W b).regs.read 21#5 = aa) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  intro r
  induction r with
  | zero =>
    intro i W hr hW h19 h20 h21
    exact vad_iter hz hloc hn48 (by omega) hW h19 h20 h21 hdone fun V h => absurd h (by omega)
  | succ r ih =>
    intro i W hr hW h19 h20 h21
    exact vad_iter hz hloc hn48 (by omega) hW h19 h20 h21 hdone fun V _ hV a1 a2 a3 =>
      ih (i + 1) V (by omega) hV a1 a2 a3

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX10
/-!
# q850 Task B (VecX10): `vio_loop` (induction over `vio_head`) and the frees' tail `vfr_tail`
(`0x1003578`-`0x100359c`: free `ia`, `aa`, `nb`, libc `free(adl)`, `free(iol)`) to `VE`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem vio_loop (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (hn48 : 8 * ios.length ≤ 2 ^ 48)
    (hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs)
        (BitVec.ofNat 64 (0x1001000 + 0x255c)) W0 V →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    ∀ r i (W : Bool → State), ios.length - i = r + 1 →
      VFS H E C env p s Y kind vs ads ios adl iol N Q2
        (uPre (vs.getD 1 0) ads ios nb aa ia abs ++ ioF ip ibs obs ios i) (BitVec.ofNat 64 (0x1001000 + 0x2548)) W0 W →
      (∀ b, (W b).regs.read 19#5 = ia + BitVec.ofNat 64 (24 * i + 8)) →
      (∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 (ios.length - i)) →
      (∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  intro r
  induction r with
  | zero =>
    intro i W hr hW h19 h23 h20
    exact vio_head (i := i) (W := W) hz hloc hn48 (by omega) hW h19 h23 h20 hdone
      (fun V h _ _ _ _ => absurd h (by omega))
  | succ r ih =>
    intro i W hr hW h19 h23 h20
    exact vio_head (i := i) (W := W) hz hloc hn48 (by omega) hW h19 h23 h20 hdone
      (fun V _ hV a1 a2 a3 => ih (i + 1) V (by omega) hV a1 a2 a3)

theorem fcIa : Q850.Seal.FreeCode 0x257c 0x2c1c#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem fcAa : Q850.Seal.FreeCode 0x2584 0x2c14#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem fcNb : Q850.Seal.FreeCode 0x258c 0x2c0c#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Frees' tail, part 1 (`0x1003578`-`0x100358c`): `OPENSSL_free` of `ia`, `aa`, `nb`. -/
theorem vfr_t1 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2
        ([(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ [(ia, 24 * ios.length)])
        (BitVec.ofNat 64 (0x1001000 + 0x2578)) W0 W)
    (h21 : ∀ b, (W b).regs.read 21#5 = aa)
    (h : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2 ([] ++ [])
        (BitVec.ofNat 64 (0x1001000 + (0x258c + 4))) W0 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hV0 := hW.va
  -- ldr x0, [sp, #0x48]
  refine vL hz htl 0x2578 .W64 .X64 0#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2578 (by decide) (by decide)) rfl (by decide) hV0
    (fun b => vspal hz (fun b => (hV0.r b).sp) b _) (fun b => vspea (fun b => (hV0.r b).sp) b 0x48)
    (fun b => canRead_rw (vfrw hz hV0 b 0x48 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [vfs_fr64 hW b 0x48 (by omega)]; exact (hloc b).m48)
    fun V1 hV1 r1 m1 => ?_
  have hW1 := vfs_mem hW hV1 m1
  refine vfs_free hz (A' := [(nb, vs.getD 1 0), (aa, 16 * ads.length)]) (B' := []) (u := ia)
    (m := 24 * ios.length) fcIa hW1 (fun b => by rw [r1 b, rws])
    (fun b => (hloc b).pre _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))
    fun V2 hW2 k2 => ?_
  have x21 : ∀ b, (V2 b).regs.read 21#5 = aa := fun b => by
    rw [k2 b _ (by decide) (by decide), r1 b, rwn _ _ (by decide), h21 b]
  -- mov x0, x21
  refine vR hz htl 0x2580 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 21#5) .LSL 0)
    (fun b => (V2 b).regs.write 0#5 aa) (BitVec.ofNat 64 (0x1001000 + (0x2580 + 4))) (fun b => (V2 b).pstate)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2580 (by decide) (by decide))
    hW2.va (fun b => by rw [exec_movx _ _ _ rfl rfl, hW2.va.pc b, x21 b]; rfl)
    (fun r hr => by
      by_cases hr0 : r = 0#5
      · subst hr0; rw [rws, rws]
      · rw [rwn _ _ hr0, rwn _ _ hr0]; exact hW2.va.xi.low.1 r hr) (fun hf => hW2.va.xi.low.2.2.2.1 hf)
    (fun b => by rw [rwn _ _ (by decide)]) fun V3 hV3 r3 m3 _ => ?_
  have hW3 := vfs_mem hW2 hV3 m3
  have hmA : (aa, 16 * ads.length) ∈ (nb, vs.getD 1 0) :: (aa, 16 * ads.length) :: abs.zip ads ++
      [(ia, 24 * ios.length)] ++ (ibs.zip ios ++ if ip then [] else obs.zip ios) :=
    by simp
  have hpA : ∀ b, readLe (W0 b).mem (aa - 8#64) 8 = max (16 * ads.length) 1 := fun b => (hloc b).pre (aa, 16 * ads.length) hmA
  rw [show ([(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ [] : List (BitVec 64 × Nat)) =
    [(nb, vs.getD 1 0)] ++ [(aa, 16 * ads.length)] ++ [] from rfl] at hW3
  refine vfs_free hz (A' := [(nb, vs.getD 1 0)]) (B' := []) (u := aa) (m := 16 * ads.length) fcAa hW3
    (fun b => by rw [r3 b, rws])
    hpA fun V4 hW4 _ => ?_
  have hV4 := hW4.va
  -- ldr x0, [sp, #0x38]
  refine vL hz htl 0x2588 .W64 .X64 0#5 (.Offset .sp 0x38#64) (vq p + BitVec.ofNat 64 0x38) nb rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x2588 (by decide) (by decide)) rfl (by decide) hV4
    (fun b => vspal hz (fun b => (hV4.r b).sp) b _) (fun b => vspea (fun b => (hV4.r b).sp) b 0x38)
    (fun b => canRead_rw (vfrw hz hV4 b 0x38 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [vfs_fr64 hW4 b 0x38 (by omega)]; exact (hloc b).m38)
    fun V5 hV5 r5 m5 => ?_
  have hW5 := vfs_mem hW4 hV5 m5
  rw [show ([(nb, vs.getD 1 0)] ++ [] : List (BitVec 64 × Nat)) =
    [] ++ [(nb, vs.getD 1 0)] ++ [] from rfl] at hW5
  exact vfs_free hz (A' := []) (B' := []) (u := nb) (m := vs.getD 1 0) fcNb hW5
    (fun b => by rw [r5 b, rws])
    (fun b => (hloc b).pre (nb, vs.getD 1 0) (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))))
    fun V6 hW6 _ => h V6 hW6

/-- Frees' tail, part 2 (`0x1003590`-`0x100359c`): libc `free(adl)`, `free(iol)`, to `VE`. -/
theorem vfr_t2 (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 ([] ++ [])
        (BitVec.ofNat 64 (0x1001000 + (0x258c + 4))) W0 W)
    (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hV0 := hW.va
  -- ldur x0, [x29, #-0x18]
  refine vL hz htl 0x2590 .W64 .X64 0#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffe8#64)
    (vq p + BitVec.ofNat 64 0x78) adl rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2590 (by decide) (by decide)) rfl (by decide) hV0
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV0.x29 b) b 0x78 _ (by decide))
    (fun b => canRead_rw (vfrw hz hV0 b 0x78 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [vfs_fr64 hW b 0x78 (by omega)]; exact (hloc b).m78)
    fun V7 hV7 r7 m7 => ?_
  have hS : (secU p ([] ++ [])).Sub (drvSec p false) :=
    ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ha.elim id fun ⟨e, he, _⟩ => by
      simp at he⟩
  have eL : lsts adl iol ads ios ++ oBlks ([] ++ []) ++ N = lblk adl ads.length ++ (lblk iol ios.length ++ N) := by
    simp [lsts, oBlks]
  have hV7' := vat_lx (vat_sec hV7 hS) eL
  have hO4 := (lfv hz).2.2.2
  have hO1 : ∀ x, InLive (p.O ++ N) x → InLive (p.L ++ (lblk iol ios.length ++ N)) x := by
    rintro x ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact Q850.Seal.inLive_l (hO4 x ⟨e, he, hea⟩)
    · exact Q850.Seal.inLive_r (Q850.Seal.inLive_r ⟨e, he, hea⟩)
  refine vr_free_pf' hz (o := 0x2594) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x2594 (by decide) (by decide))
    (by decide) (by decide) hV7' hO1 (fun b => by rw [r7 b, rws])
    (fun hn => ha0 (List.length_eq_zero_iff.1 hn)) fun W8 hV8 hK8 => ?_
  -- ldur x0, [x29, #-0x28]
  have hV8' := vat_pc hV8 (pc' := BitVec.ofNat 64 (0x1001000 + 0x2598)) rfl
  refine vL hz htl 0x2598 .W64 .X64 0#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd8#64)
    (vq p + BitVec.ofNat 64 0x68) iol rfl (by decide) (by decide)
    (Q850.Seal.nl_29 0x2598 (by decide) (by decide)) rfl (by decide) hV8'
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => vfpea (fun b => hV8'.x29 b) b 0x68 _ (by decide))
    (fun b => canRead_rw (vfrw hz hV8' b 0x68 (by decide)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [lk64 hK8 b 0x68 (by omega) (fun _ _ h => h), m7 b, vfs_fr64 hW b 0x68 (by omega)]
      exact (hloc b).m68)
    fun V9 hV9 r9 m9 => ?_
  have hO2 : ∀ x, InLive (p.O ++ N) x → InLive (p.L ++ N) x := by
    rintro x ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact Q850.Seal.inLive_l (hO4 x ⟨e, he, hea⟩)
    · exact Q850.Seal.inLive_r ⟨e, he, hea⟩
  refine vr_free_pf' hz (o := 0x259c) rfl (by decide) (by decide) (Q850.Seal.nl_29 0x259c (by decide) (by decide))
    (by decide) (by decide) hV9 hO2 (fun b => by rw [r9 b, rws])
    (fun hn => hi0 (List.length_eq_zero_iff.1 hn)) fun W10 hV10 _ => ?_
  have cP := hW.cp
  have cN := hW.cn
  have cT := hW.ct
  have e1 : Q850.Seal.costP (lsts adl iol ads ios ++ oBlks ([] ++ [])) =
      Q850.Seal.costP (lblk adl ads.length) + Q850.Seal.costP (lblk iol ios.length) := by
    simp [Q850.Seal.costP, lsts, oBlks]
  have e2 : Q850.Seal.costC (lsts adl iol ads ios ++ oBlks ([] ++ [])) =
      Q850.Seal.costC (lblk adl ads.length) + Q850.Seal.costC (lblk iol ios.length) := by
    simp [Q850.Seal.costC, lsts, oBlks]
  have e3 : Q850.Seal.costB (lsts adl iol ads ios ++ oBlks ([] ++ [])) =
      Q850.Seal.costB (lblk adl ads.length) + Q850.Seal.costB (lblk iol ios.length) := by
    simp [Q850.Seal.costB, lsts, oBlks]
  rw [e1] at cP hV10
  rw [e2] at cN hV10
  rw [e3] at cT hV10
  exact h W10 ⟨vat_cr (vat_pc hV10 (by decide)) (by omega) (by omega) (by omega), hW.nO, hW.nne⟩

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX11
/-!
# q850 Task B (VecX11): the frees from `0x1003528` (`vfr_ads`: `0x100355c`; `vfr_ios`: `0x1003528`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

/-- `0x100355c`: `ldr x21, [sp, #0x30]`; `cbz x20`; `mov x19, x21`; the ad loop; the tail to `VE`. -/
theorem vfr_ads (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs)
        (BitVec.ofNat 64 (0x1001000 + 0x255c)) W0 W)
    (h20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length)
    (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hV0 := hW.va
  have hla := (hloc false).labs
  have hn48 : 8 * ads.length ≤ 2 ^ 48 :=
    nads_bnd hz (lr_of_vr ((vat_lx hV0 (List.append_assoc _ _ _)).r false))
  -- ldr x21, [sp, #0x30]
  refine vL hz htl 0x255c .W64 .X64 21#5 (.Offset .sp 0x30#64) (vq p + BitVec.ofNat 64 0x30) aa rfl
    (by decide) (by decide) (Q850.Seal.nl_29 0x255c (by decide) (by decide)) rfl (by decide) hV0
    (fun b => vspal hz (fun b => (hV0.r b).sp) b _) (fun b => vspea (fun b => (hV0.r b).sp) b 0x30)
    (fun b => canRead_rw (vfrw hz hV0 b 0x30 (by decide)))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [vfs_fr64 hW b 0x30 (by omega)]; exact (hloc b).m30)
    fun V1 hV1 r1 m1 => ?_
  have hW1 := vfs_mem hW hV1 m1
  have x20 : ∀ b, (V1 b).regs.read 20#5 = BitVec.ofNat 64 ads.length := fun b => by
    rw [r1 b, rwn _ _ (by decide), h20 b]
  have x21 : ∀ b, (V1 b).regs.read 21#5 = aa := fun b => by rw [r1 b, rws]
  have hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2
      ([(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ [(ia, 24 * ios.length)])
      (BitVec.ofNat 64 (0x1001000 + 0x2578)) W0 V → (∀ b, (V b).regs.read 21#5 = aa) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := fun V hV h21 =>
    vfr_t1 hz hloc hV h21 fun V' hV' => vfr_t2 hz hloc ha0 hi0 hV' h
  by_cases hn : ads.length = 0
  · -- cbz x20 (taken)
    refine vR hz htl 0x2560 (.cbz .W64 false (.gpr 20#5) 0x18#64) (fun b => (V1 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2578)) (fun b => (V1 b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2560 (by decide) (by decide)) hV1
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl, x20 b, hV1.pc b, if_pos (by rw [hn])]; rfl)
      (fun i hi => hV1.xi.low.1 i hi) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V2 hV2 r2 m2 _ => ?_
    have hW2 := vfs_mem hW1 hV2 m2
    have e : uPre (vs.getD 1 0) ads ios nb aa ia abs =
        [(nb, vs.getD 1 0), (aa, 16 * ads.length)] ++ [(ia, 24 * ios.length)] := by
      rw [← adF_zero, ← adF_len (nl := vs.getD 1 0) (ios := ios) (nb := nb) (aa := aa) (ia := ia) hla, hn]
    rw [e] at hW2
    exact hdone V2 hW2 fun b => by rw [r2 b, x21 b]
  · -- cbz x20 (not taken)
    refine vR hz htl 0x2560 (.cbz .W64 false (.gpr 20#5) 0x18#64) (fun b => (V1 b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x2560 + 4))) (fun b => (V1 b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2560 (by decide) (by decide)) hV1
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl, x20 b, hV1.pc b,
          if_neg (fun e => hn ((ofNat_eq_iff (by omega) (by omega)).1 e)), pc4])
      (fun i hi => hV1.xi.low.1 i hi) (fun hf => hV1.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V2 hV2 r2 m2 _ => ?_
    have hW2 := vfs_mem hW1 hV2 m2
    -- mov x19, x21
    refine vR hz htl 0x2564 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 21#5) .LSL 0)
      (fun b => (V2 b).regs.write 19#5 aa) (BitVec.ofNat 64 (0x1001000 + (0x2564 + 4)))
      (fun b => (V2 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2564 (by decide) (by decide)) hV2
      (fun b => by
        have hx : (V2 b).regs.read 21#5 = aa := by rw [r2 b, x21 b]
        rw [exec_movx _ _ _ rfl rfl, hx, hV2.pc b, pc4])
      (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 19#5 _)
      (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
      fun V3 hV3 r3 m3 _ => ?_
    have hW3 := vfs_mem hW2 hV3 m3
    rw [← adF_zero] at hW3
    exact vad_loop hz hloc hn48 hdone (ads.length - 1) 0 V3 (by omega) hW3
      (fun b => by rw [r3 b, rws, Nat.mul_zero]; exact (BitVec.add_zero aa).symm)
      (fun b => by rw [r3 b, rwn _ _ (by decide), r2 b, x20 b, Nat.sub_zero])
      (fun b => by rw [r3 b, rwn _ _ (by decide), r2 b, x21 b])

/-- `0x1003528`: `cbz x23`; `ldr x8, [sp, #0x48]`; `add x19, x8, #8`; `b`; the io loop; `vfr_ads`. -/
theorem vfr_ios (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat} {adl iol : BitVec 64} {ip : Bool}
    {nb aa ia : BitVec 64} {abs ibs obs : List (BitVec 64)} {N : Live} {Q2 : List (BitVec 32)}
    {W0 W : Bool → State}
    (hloc : ∀ b, VLoc p kind vs ads ios adl iol ip nb aa ia abs ibs obs (W0 b).mem)
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
    (hW : VFS H E C env p s Y kind vs ads ios adl iol N Q2
        (uPre (vs.getD 1 0) ads ios nb aa ia abs ++ ioF ip ibs obs ios 0)
        (BitVec.ofNat 64 (0x1001000 + 0x2528)) W0 W)
    (h20 : ∀ b, (W b).regs.read 20#5 = BitVec.ofNat 64 ads.length)
    (h23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 ios.length)
    (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hV0 := hW.va
  have hli := (hloc false).libs
  have hlo := (hloc false).lobs
  have hn48 : 8 * ios.length ≤ 2 ^ 48 :=
    nios_bnd hz (lr_of_vr ((vat_lx hV0 (List.append_assoc _ _ _)).r false))
  have hdone : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2 (uPre (vs.getD 1 0) ads ios nb aa ia abs)
      (BitVec.ofNat 64 (0x1001000 + 0x255c)) W0 V → (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := fun V hV h20 =>
    vfr_ads hz hloc ha0 hi0 hV h20 h
  by_cases hn : ios.length = 0
  · -- cbz x23 (taken)
    refine vR hz htl 0x2528 (.cbz .W64 false (.gpr 23#5) 0x34#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x255c)) (fun b => (W b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2528 (by decide) (by decide)) hV0
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl, h23 b, hV0.pc b, if_pos (by rw [hn])]; rfl)
      (fun i hi => hV0.xi.low.1 i hi) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V1 hV1 r1 m1 _ => ?_
    have hW1 := vfs_mem hW hV1 m1
    have e := ioF_len (ip := ip) hli hlo
    rw [hn] at e
    rw [e, List.append_nil] at hW1
    exact hdone V1 hW1 fun b => by rw [r1 b, h20 b]
  · -- cbz x23 (not taken)
    refine vR hz htl 0x2528 (.cbz .W64 false (.gpr 23#5) 0x34#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x2528 + 4))) (fun b => (W b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2528 (by decide) (by decide)) hV0
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl, h23 b, hV0.pc b,
          if_neg (fun e => hn ((ofNat_eq_iff (by omega) (by omega)).1 e)), pc4])
      (fun i hi => hV0.xi.low.1 i hi) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V1 hV1 r1 m1 _ => ?_
    have hW1 := vfs_mem hW hV1 m1
    -- ldr x8, [sp, #0x48]
    refine vL hz htl 0x252c .W64 .X64 8#5 (.Offset .sp 0x48#64) (vq p + BitVec.ofNat 64 0x48) ia rfl
      (by decide) (by decide) (Q850.Seal.nl_29 0x252c (by decide) (by decide)) rfl (by decide) hV1
      (fun b => vspal hz (fun b => (hV1.r b).sp) b _) (fun b => vspea (fun b => (hV1.r b).sp) b 0x48)
      (fun b => canRead_rw (vfrw hz hV1 b 0x48 (by decide)))
      (fun b => by simp only [ldVal, Mem.readSized]; rw [vfs_fr64 hW1 b 0x48 (by omega)]; exact (hloc b).m48)
      fun V2 hV2 r2 m2 => ?_
    have hW2 := vfs_mem hW1 hV2 m2
    -- add x19, x8, #8
    refine vR hz htl 0x2530 (.addSubImm .W64 .ADD (.gpr 19#5) (.gpr 8#5) 8#12 false)
      (fun b => (V2 b).regs.write 19#5 (ia + BitVec.ofNat 64 (24 * 0 + 8)))
      (BitVec.ofNat 64 (0x1001000 + (0x2530 + 4))) (fun b => (V2 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x2530 (by decide) (by decide)) hV2
      (fun b => by
        have hx : (V2 b).regs.read 8#5 = ia := by rw [r2 b, rws]
        rw [exec_addi _ _ _ _ rfl rfl, hx, hV2.pc b, pc4]; rfl)
      (pubR (R := fun b => (V2 b).regs) (fun i hi => hV2.xi.low.1 i hi) 19#5 _)
      (fun hf => hV2.xi.low.2.2.2.1 hf) (fun b => by rw [rwn _ _ (by decide)])
      fun V3 hV3 r3 m3 _ => ?_
    have hW3 := vfs_mem hW2 hV3 m3
    -- b 0x1003548
    refine vR hz htl 0x2534 (.b 0x14#64) (fun b => (V3 b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2548)) (fun b => (V3 b).pstate) rfl (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) (Q850.Seal.nl_29 0x2534 (by decide) (by decide)) hV3
      (fun b => by rw [Q786.exec_b, hV3.pc b]; rfl)
      (fun q hq => hV3.xi.low.1 q hq) (fun hf => hV3.xi.low.2.2.2.1 hf) (fun _ => rfl) fun V4 hV4 r4 m4 _ => ?_
    have hW4 := vfs_mem hW3 hV4 m4
    exact vio_loop hz hloc hn48 hdone (ios.length - 1) 0 V4 (by omega) hW4
      (fun b => by rw [r4 b, r3 b, rws])
      (fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b, h23 b, Nat.sub_zero])
      (fun b => by rw [r4 b, r3 b, rwn _ _ (by decide), r2 b, rwn _ _ (by decide), r1 b, h20 b])

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecX12
/-!
# q850 Task B (VecX12): **`vr_frees_pf`**, the frees `0x100351c`-`0x100359c` from `VC` to `VE`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}

theorem fcTag : Q850.Seal.FreeCode 0x2524 0x2c74#64 := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **The frees** (`0x100351c`-`0x100359c`): the tag (unless `openv`), the io and ad buffers, the arrays,
the nonce, `free(adl)`, `free(iol)`. -/
theorem vr_frees_pf (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
    (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := Q786.tokLike_tokStop s
  have hloc := hW.loc
  have hF0 := vfs_of_vc hz hW hp
  have hF := vfs_mem hF0 (vat_pc hF0.va (pc' := BitVec.ofNat 64 (0x1001000 + 0x251c)) (by decide)) (fun _ => rfl)
  have hV0 := hF.va
  have hU := hW.hU
  have hrest : ∀ V, VFS H E C env p s Y kind vs ads ios adl iol N Q2
      (uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [])
      (BitVec.ofNat 64 (0x1001000 + 0x2528)) W V →
      (∀ b, (V b).regs.read 20#5 = BitVec.ofNat 64 ads.length) →
      (∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 ios.length) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := fun V hV h20 h23 => by
    rw [List.append_nil, uSec_pre] at hV
    exact vfr_ios hz hloc ha0 hi0 hV h20 h23 h
  by_cases hk : kind = 1
  · have ht := hW.t0 hk
    have eU : U = uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [] := by
      rw [hU]; simp [uTag, hk]
    rw [eU] at hV0 hF
    -- cbz x25 (taken)
    refine vR hz htl 0x251c (.cbz .W64 false (.gpr 25#5) 0xc#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + 0x2528)) (fun b => (W b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x251c (by decide) (by decide)) hV0
      (fun b => by rw [exec_cbz64 _ _ _ rfl, hW.x25 b, ht, hV0.pc b, if_pos rfl]; rfl)
      (fun i hi => hV0.xi.low.1 i hi) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V1 hV1 r1 m1 _ => ?_
    exact hrest V1 (vfs_mem hF hV1 m1) (fun b => by rw [r1 b, hW.x20 b]) (fun b => by rw [r1 b, hW.x23 b])
  · have hmT : (tb, vs.getD 2 0) ∈ U := by rw [hU]; simp [uTag, hk]
    have hbb := (vblk_bnd hz (lr_of_vr (hW.va.r false))
      (List.mem_append_left _ (List.mem_append_right _ (blk_mem_oBlks hmT)))).1
    have h8 := (Q850.Seal.blk_bnd0 hbb).1
    have htb : tb ≠ 0#64 := fun e => by rw [e] at h8; simp at h8
    have eU : U = uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs ++ [(tb, vs.getD 2 0)] ++ [] := by
      rw [hU]; simp [uTag, hk]
    rw [eU] at hV0 hF
    -- cbz x25 (not taken)
    refine vR hz htl 0x251c (.cbz .W64 false (.gpr 25#5) 0xc#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0x251c + 4))) (fun b => (W b).pstate) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (Q850.Seal.nl_29 0x251c (by decide) (by decide)) hV0
      (fun b => by rw [exec_cbz64 _ _ _ rfl, hW.x25 b, hV0.pc b, if_neg htb, pc4])
      (fun i hi => hV0.xi.low.1 i hi) (fun hf => hV0.xi.low.2.2.2.1 hf) (fun _ => rfl)
      fun V1 hV1 r1 m1 _ => ?_
    have hW1 := vfs_mem hF hV1 m1
    -- mov x0, x25
    refine vR hz htl 0x2520 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 25#5) .LSL 0)
      (fun b => (V1 b).regs.write 0#5 tb) (BitVec.ofNat 64 (0x1001000 + (0x2520 + 4)))
      (fun b => (V1 b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (Q850.Seal.nl_29 0x2520 (by decide) (by decide)) hV1
      (fun b => by
        have hx : (V1 b).regs.read 25#5 = tb := by rw [r1 b, hW.x25 b]
        rw [exec_movx _ _ _ rfl rfl, hx, hV1.pc b, pc4])
      (fun r hr => by
        by_cases hr0 : r = 0#5
        · subst hr0; rw [rws, rws]
        · rw [rwn _ _ hr0, rwn _ _ hr0]; exact hV1.xi.low.1 r hr) (fun hf => hV1.xi.low.2.2.2.1 hf)
      (fun b => by rw [rwn _ _ (by decide)]) fun V2 hV2 r2 m2 _ => ?_
    have hW2 := vfs_mem hW1 hV2 m2
    refine vfs_free hz (A' := uSec (vs.getD 1 0) ads ios ip nb aa ia abs ibs obs) (B' := []) (u := tb)
      (m := vs.getD 2 0) fcTag hW2 (fun b => by rw [r2 b, rws]) (fun b => hW.kt hk b) fun V3 hW3 k3 => ?_
    exact hrest V3 hW3
      (fun b => by rw [k3 b _ (by decide) (by decide), r2 b, rwn _ _ (by decide), r1 b, hW.x20 b])
      (fun b => by rw [k3 b _ (by decide) (by decide), r2 b, rwn _ _ (by decide), r1 b, hW.x23 b])

end Q850.Vec
end

section
-- module Solutions.Q850V3.VecRBlue
/-!
# q850 Task B: the sub-blueprint of `vec_rest` (`0x10030d4` to `main`)

Phases (continuation lemmas over `VEnv`; the malformed exits inside return `0` through `VRet`,
short standard input goes to `exit(2)` at `0x100321c`, `exit(3)` at `0x10032e4` is dead):
- `vr_list1` `0x10030d4`-`0x10030e4`: `list(&cur, &adl, &nad)`; `w0 = 0` -> `0x1002e7c` (return 0);
- `vr_list2` `0x10030e8`-`0x10030f8`: `list(&cur, &iol, &nio)`; `w0 = 0` -> `0x1003134`
  (`free(adl)`, return 0);
- `vr_tail`  `0x10030fc`-`0x100313c`, `0x1003140`/`0x10035d8`: `inplace_tail` (else `free(adl)`,
  `free(iol)`, return 0); the locals `[sp+40] = slot`, `[sp+24] = x22`, `[x29-60] = !ip`; to
  `0x1003150`;
- `vparse`: the parsed token (`vtok`);
- `vr_sec`   `0x1003150`-`0x10032e8`: the nonce (`secret`), the ad iovec array and one `secret`
  per ad entry, the io iovec array and per io entry a `secret` (and an `xalloc` unless in place);
  to `0x10032ec`;
- `vr_tag`   `0x10032ec`-`0x1003354`/`0x1003394`: `xalloc(mt)` (`sealv`), `secret(tl)`
  (`openvd`), none (`openv`); to `0x1003358` (`sealv`) or `0x1003398`;
- `vr_aead`  to `0x10033f8`: `EVP_AEAD_CTX_sealv`/`_openv`/`_openv_detached` (`CtxOk`);
- `vr_outs`  `0x10033f8`-`0x1003518`, `0x10035a8`-`0x10035d4`: the status byte, the outputs
  (`write_u64` of `openv`'s count, the per-iovec loop, `sealv`'s tag); to `0x100351c`;
- `vr_frees` `0x100351c`-`0x100359c`: `OPENSSL_free` per buffer, `free(adl)`, `free(iol)`; to
  `0x10035a0`;
- `vr_fin`   `0x10035a0`: `w0 = 1`, the epilogue, `VRet`.

The states after the in-place test (`VSec`, `VTg`, `VC`, `VE`) are first takes, to be
refined when their phases are proved.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Vec

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s Y : Bool → State} {kind : Nat} {vs : List Nat} {j : Nat}


-- `vr_sec`: proved as `vr_sec_pf` (VecS29).

-- `vr_tag`: proved as `vr_tag_pf` (VecG5), on `VSec` + the requests `CR … (vtagR …)` (from `vr_sec_pf2`),
-- to the refined tag state `VG` (VecG2).

/-- The frees (`0x100351c`-`0x100359c`). -/
theorem vr_frees_q850v_oai (hz : VEnv k H E C env p s Y kind vs j) {ads ios : List Nat}
    {adl iol : BitVec 64} {ip : Bool} {nb aa ia tb : BitVec 64} {abs ibs obs : List (BitVec 64)}
    {U : List (BitVec 64 × Nat)} {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : VC H E C env p s Y kind vs ads ios adl iol ip nb aa ia tb abs ibs obs U N Q2 0x100351c#64 W)
    (hp : parseTok p.tok = some (vtok kind vs ads ios ip))
    (ha0 : ads = [] → adl = 0#64) (hi0 : ios = [] → iol = 0#64)
    (h : ∀ V, VE H E C env p s Y kind vs ads ios N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  vr_frees_pf hz hW hp ha0 hi0 h

end Q850.Vec
end

theorem solution : type_of% @Q850.Vec.vr_frees_q850v_oai := @Q850.Vec.vr_frees_q850v_oai

-- Prove2me | solution 1 for ChachaPolyCt.minv_mallocOk_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T12:55:31.442712+00:00
-- url     : https://prove2.me/submissions/8554dcec-9fa8-4188-8b21-87e61de03898
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std.Tactic.BVDecide
import Theorems.hex_1d.hex_22.Thm_ChachaPolyCt_minv_mallocImplOk_v2
import Theorems.hex_b1.hex_c6.Thm_ChachaPolyCt_minv_frame_v2
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
import Theorems.hex_6d.hex_24.Thm_Arm64Ct_runTo_of_reaches
import Theorems.hex_c3.hex_18.Thm_Arm64Ct_runTo_stop
import Theorems.hex_3d.hex_b3.Thm_Arm64Ct_lowEq_refl
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The code segment as `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

/-- The instruction word at file offset `o` of the code segment. -/
def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

end Q772

end
end

section
section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

/-! ## `frame` and `bound` -/


end Q772

namespace Q772

end Q772

end
end

section
section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772

end
end

section
section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

end Q772

namespace Q772

end Q772

end
end

section
section
open Arm64 ChachaPolyCt

namespace Q772


end Q772

end
end

section
section
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-- Both runs enter a callee whose return address and stack pointer are those of the outer
call `s`: the callee's return is the outer call's return, and its nested run is the outer
call's. -/
theorem tail {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {s T : Bool → State}
    (hc : Arm64Ct.CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ Arm64Ct.CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : Arm64Ct.LowEq (secIn p) (T false) (T true))
    (h30 : ∀ b, (T b).regs.read 30 = (s b).regs.read 30) (hsp : ∀ b, (T b).sp = (s b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, Arm64Ct.CallStop (s b) (U b)) →
      (∀ b, Loaded (U b)) →
      Arm64Ct.LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) → Q U) :
    Arm64Ct.TReach prog (fun b => Arm64Ct.NStop Outer (s b)) T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  have hex : ∀ b, ∃ U tr, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) U tr := fun b =>
    Arm64Ct.runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b)
      (hns b) (hpre b) (hpre b) (Arm64Ct.lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, Arm64Ct.RunTo prog (Arm64Ct.CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  have eC : ∀ b, Arm64Ct.CallStop (T b) = Arm64Ct.CallStop (s b) := by
    intro b; funext u; unfold Arm64Ct.CallStop; rw [h30 b, hsp b]
  have eN : ∀ b, Arm64Ct.NStop Outer (T b) = Arm64Ct.NStop Outer (s b) := by
    intro b; funext u; unfold Arm64Ct.NStop; rw [eC b, hsp b]
  refine ⟨trs, U, fun b => ?_, heq, h w U (fun b => ?_) (fun b => by cases b <;> assumption)
    hlowU (fun b => by cases b <;> assumption)⟩
  · have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b) (U b) (trs b) (rU b)
    show Arm64Ct.RunTo prog (Arm64Ct.NStop Outer (s b)) (T b) (U b) (trs b)
    rw [← eN b]; exact hn
  · rw [← eC b]; exact Arm64Ct.runTo_stop (rU b)

/-! ## Steps before the tail branch -/

theorem nns {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (t.regs.read 30).toNat < 0x100b300) (hpv : 0x100b300 ≤ pcv.toNat)
    (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

theorem ncs {u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : (u.regs.read 30).toNat < 0x100b300) (hpv : 0x100b300 ≤ pcv.toNat) :
    ¬ Arm64Ct.CallStop u u := by
  rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
  · rw [hpc] at h1; rw [← h1] at hra; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1

/-- One instruction of the prefix, the same in both runs. -/
theorem tst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b300)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b))
      (fun b => f b (S b)) Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : 0x100b300 ≤ pcv.toNat ∧ ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff f hdec ha ho h4 hi hg hpc
    (fun b => nns (hg b).2.1 (hpc b) (hra b) hpv.1 (hsp b) hpv.2) hx he hc h

/-! ## Return sites -/

theorem sites_all (e : BitVec 64) (h : (returnSites e).all (fun r => decide (r.toNat < 0x100b300)) = true) :
    ∀ r ∈ returnSites e, r.toNat < 0x100b300 := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa using this

theorem mallocSites_lt : ∀ r ∈ returnSites mallocAddr, r.toNat < 0x100b300 :=
  sites_all _ (by decide +kernel)

/-! ## A state with only its program counter changed -/

theorem hcp_pc {env : HeapEnv} {p : HeapArgs} {s : State} (x : BitVec 64)
    (h : HeapCallPre MInv_v2 env p s) : HeapCallPre MInv_v2 env p { s with pc := x } :=
  ⟨minv_frame_v2 env p.L p.R p.b p.n p.t s _ h.1
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem lowEq_pc {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂) (x : BitVec 64) :
    Arm64Ct.LowEq S { s₁ with pc := x } { s₂ with pc := x } := by
  obtain ⟨a, b, c, d, e, f, g, hsp, _, rest⟩ := h
  exact ⟨a, b, c, d, e, f, g, hsp, rfl, rest⟩

/-! ## `malloc` -/

theorem mallocOk (k : State → State) (hk : KernelOk k) :
    HeapMallocOk (kernelProgram k) MInv_v2 := by
  intro env
  have hc := minv_mallocImplOk_v2 k hk env
  unfold Arm64Ct.CtCall at hc
  unfold ChachaPolyCt.CtCall Arm64Ct.CtCall
  refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hil _ hpre hlow => ?_)
  have hra : ∀ b, ((s b).regs.read 30).toNat < 0x100b300 :=
    fun b => mallocSites_lt _ (hpre b).2.2.2.1
  have hg : Q772.Good s := fun b => ⟨Q772.code_of_loaded (hil b), hrun b, (hpre b).2.1⟩
  refine tst 0x100b31c#64 0xa31c (.b 0x1440#64) [] (fun _ u => { u with pc := 0x100c75c#64 })
    rfl hg hpc hra (fun _ => Nat.le_refl _) (fun b => ?_) (fun b => ?_) Q772.clean_nil ?_
  · simp only [execInstPure, hpc b, CpuState.setPC]; rfl
  · unfold instEffects; rw [(hpre b).2.1]; rfl
  refine tail hc p (fun _ => rfl) hrun (fun b => hil b)
    (fun b => ncs (pcv := 0x100c75c#64) (hrun b) rfl (hra b) (by decide)) (fun b => ?_) (lowEq_pc hlow _)
    (fun _ => rfl) (fun _ => rfl) ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpre b
    exact ⟨h1, h2, h3, List.mem_append_left _ (List.mem_append_left _ h4),
      hcp_pc _ h5, h6⟩
  · intro w U hcs hilU hlowU hpost
    exact ⟨hcs, hilU false, hilU true, w, hlowU, hpost⟩

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

/-! ## The states of the prefix -/

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2

theorem ChachaPolyCt.minv_mallocOk_v2_dev :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) MInv_v2 := Q812W2.mallocOk

end
end

section
open ChachaPolyCt

open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → HeapMallocOk (kernelProgram k) MInv_v2 := by
  apply ChachaPolyCt.minv_mallocOk_v2_dev <;> assumption

end

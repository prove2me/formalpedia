-- Prove2me | solution 1 for Q783.c7_ok_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:08.737498+00:00
-- url     : https://prove2.me/submissions/87be9f6b-3d44-4e0d-80ae-b139a2f8418a

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_5a.hex_aa.Thm_Q772_Reach_done_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_3c.hex_f9.Thm_Q772_Wrote_w32_q809l
import Theorems.hex_9b.hex_56.Thm_Q772_al_gpr_q809l
import Theorems.hex_27.hex_ba.Thm_Q772_am_un_q809l
import Theorems.hex_bc.hex_a5.Thm_Q772_canRead_rw_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_78.hex_0a.Thm_Q772_clean_nil_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_78.hex_07.Thm_Q772_code_of_loaded_q809l
import Theorems.hex_a7.hex_74.Thm_Q772_evalAddrMode_st_q809l
import Theorems.hex_ce.hex_53.Thm_Q772_inbuf_off_q809l
import Theorems.hex_24.hex_b4.Thm_Q772_read32_write32_same_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_b3.hex_7f.Thm_Q772_read_write_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_82.hex_11.Thm_Q772_x_bcond_q809l
import Theorems.hex_62.hex_93.Thm_Q772_x_mov_q809l
import Theorems.hex_e7.hex_96.Thm_Q783_Ctx_facts_q809l
import Theorems.hex_43.hex_08.Thm_Q783_Reach2_seg_q809l
import Theorems.hex_6f.hex_da.Thm_Q783_Wrote_readable_q809l
import Theorems.hex_69.hex_de.Thm_Q783_ef_str_q809l
import Theorems.hex_4e.hex_a8.Thm_Q783_ex_str_q809l
import Theorems.hex_65.hex_f0.Thm_Q783_fk_ra_q809l
import Theorems.hex_51.hex_c2.Thm_Q783_frame_stack_q809l
import Theorems.hex_cb.hex_af.Thm_Q783_ras_out_q809l
import Theorems.hex_17.hex_8b.Thm_Q783_rd_ne_q809l
import Theorems.hex_73.hex_2b.Thm_Q783_readBytes_congr_q809l
import Theorems.hex_66.hex_c6.Thm_Q783_toNat_sub_add_q809l
import Theorems.hex_17.hex_43.Thm_Q783_wA_q809l
import Theorems.hex_1b.hex_82.Thm_Q783_wS_q809l

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

/-! ## Instruction fetch from `ImageLoaded` -/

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

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

/-! ## Register-only and control-flow instructions -/

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil_q809l h hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-! ## Loads and stores -/

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Q772
end

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx


end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

/-- The image stays loaded: only writable bytes outside the GOT change. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InGot x)
    (hf : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
      ¬ A (r.start + BitVec.ofNat 64 i)) : ImageLoaded s' := by
  have mr : ∀ x, s.mem.metaReadable x = true → s'.mem.metaReadable x = true := by
    intro x hx
    have hp := w.perm x
    have hv := w.vm x
    unfold Mem.metaReadable at hx ⊢
    unfold Mem.perm at hp
    unfold Mem.vmMeta at hv
    rcases h1 : s.mem.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
      rcases h2 : s'.mem.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
      rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
    simp only [] at hx
    rw [hv]; exact hx
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, mr _ b, (w.rd _ (hf r hr hfr i hi)).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [toNat_add_of_q809l gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine imageLoaded_wrote h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

end Q772
end

section
-- module Solutions.Q809L.Q772.StrBase
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

/-! ## Loads and stores -/

theorem writeReg64_st (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (d : BitVec 5) (hd : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg64 (.gpr d) v = st e (R.write d v) V M pc ps := by
  simp [CpuState.writeReg64, st, hd]

/-! ## Address modes -/

variable {e : State} {Rr : RegFile} {Vv : VRegFile} {Mm : Memory} {p : BitVec 64} {q : PState}

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

theorem awc_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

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

theorem cmp64_c (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

/-! ## Memory written -/

end Q772
end

section
-- module Solutions.Q809L.Q772.StrAlu
/-!
# q772: register and control-flow instructions on explicit states
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem rr64 (h : (n == 31#5) = false) :
    (st e R V M pc ps).readReg .W64 (.gpr n) = R.read n :=
  evalAddrMode_st_q809l _ _ _ _ _ _ _ h

theorem rr32 (h : (n == 31#5) = false) :
    (st e R V M pc ps).readReg .W32 (.gpr n) = ((R.read n).truncate 32).zeroExtend 64 := by
  show (((st e R V M pc ps).readReg64 (.gpr n)).truncate 32).zeroExtend 64 = _
  rw [evalAddrMode_st_q809l _ _ _ _ _ _ _ h]

theorem rr32z : (st e R V M pc ps).readReg .W32 .xzr = 0#64 := rfl

theorem wr64 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W64 (.gpr d) v = st e (R.write d v) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem wr32 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W32 (.gpr d) v
      = st e (R.write d ((v.truncate 32).zeroExtend 64)) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem wr64z (w : Width) (v : BitVec 64) :
    (st e R V M pc ps).writeReg w .xzr v = st e R V M pc ps := rfl

theorem adv : (st e R V M pc ps).advancePC = st e R V M (pc + 4#64) ps := rfl
theorem setps (q : PState) : (st e R V M pc ps).setPState q = st e R V M pc q := rfl
theorem setpc (q : BitVec 64) : (st e R V M pc ps).setPC q = st e R V M q ps := rfl

theorem sh0 (v : BitVec 64) : shiftVal .W64 v .LSL 0 = v := by
  show v <<< (0 % 64) = v
  simp

/-! ## 64-bit arithmetic -/

theorem x_subImm (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (st e R V M pc ps)
      = st e (R.write d (R.read n - imm.zeroExtend 64)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubImm, rr64 hn, evalAddSub, awc_sub, Bool.false_eq_true,
    if_false, if_true, wr64 hd, adv]

theorem x_cmpImm (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (cmp64 (R.read n) (imm.zeroExtend 64)) := by
  simp only [execInstPure, execAddSubImm, rr64 hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, wr64z, adv, setps]
  rfl

theorem x_addReg (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read n + R.read m)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, sh0, evalAddSub, awc_add,
    Bool.false_eq_true, if_false, wr64 hd, adv]

theorem x_cmpReg (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (cmp64 (R.read n) (R.read m)) := by
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, sh0, evalAddSub,
    Bool.false_eq_true, if_false, if_true, wr64z, adv, setps]
  rfl

/-! ## 32-bit -/

/-! ## Control flow -/

theorem x_b (off : BitVec 64) :
    execInstPure (.b off) (st e R V M pc ps) = st e R V M (pc + off) ps := rfl

theorem x_ret (hn : (n == 31#5) = false) :
    execInstPure (.ret (.gpr n)) (st e R V M pc ps) = st e R V M (R.read n) ps := by
  simp only [execInstPure, evalAddrMode_st_q809l _ _ _ _ _ _ _ hn, setpc]

theorem x_cbz (hn : (n == 31#5) = false) (off t : BitVec 64)
    (h : (if R.read n = 0#64 then pc + off else pc + 4#64) = t) :
    execInstPure (.cbz .W64 false (.gpr n) off) (st e R V M pc ps) = st e R V M t ps := by
  subst h
  simp only [execInstPure, rr64 hn, Bool.false_eq_true, if_false, beq_iff_eq]
  split <;> rfl

end Q772
end

section
-- module Solutions.Q809L.Q794.Bridge
/-!
# q794: leaf contracts on the session-13 bundles

`plainCall_of_runs`: a leaf contract (`PlainCall`) from lockstep runs of the two entry states, with
the session-12 hypothesis shape (no `EnvOk` at entry) and postcondition (no `EnvKept`). `EnvKept`
follows from `PlainPre` at entry and `PlainPost` at the stop: the thread pointer and every permission
are kept, and the bytes a leaf call may write (its outputs and the stack below `sp`) are no
`FrozenStatic` byte (outputs by `PlainPre`, the stack because it is off the image).
-/

open Arm64 ChachaPolyCt

namespace Q794

theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InThreadDesc, InErrno, InImage,
    InVmlock, vmlockAddr,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem vmlock_frozen : ∀ a, InVmlock a → FrozenStatic a := fun a h => Or.inr (Or.inr (Or.inl h))

theorem got_img : ∀ a, InGot a → InImage a := fun a h => frozen_img a (Or.inl h)

theorem got_frozen : ∀ a, InGot a → FrozenStatic a := fun a h => Or.inl h

/-- `EnvOk` is kept when the thread pointer and the image's permissions and metadata are. -/
theorem envOk_of {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hm : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) :
    EnvOk s' := by
  refine ⟨htp.trans h.1, fun a ha => ?_, fun a ha => (hvm a ha).trans (h.2.2 a ha)⟩
  have hi : InImage a := by
    unfold InWritableImage InRange at ha; unfold InImage InRange
    simp only [BitVec.toNat_ofNat] at *; omega
  obtain ⟨hp, hv⟩ := hm a hi
  obtain ⟨r1, r2⟩ := h.2.1 a ha
  refine ⟨hp.trans r1, ?_⟩
  unfold Mem.metaReadable at r2 ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : s.mem.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : s'.mem.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at r2 hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at r2
  rw [hv]; exact r2

end Q794
end

section
-- module Solutions.Q809L.Q772.CopyStep
/-!
# q772: load, store, branch and return steps for copies
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat} {R : Bool → RegFile} {M : Bool → Memory} {ps : Bool → PState}
  {C : Nat → Prop}

/-! ## Pair loads and stores -/

/-! ## Single loads and stores -/

/-! ## Flags -/

theorem cond_cc (x y : BitVec 64) : ConditionHolds .CC (cmp64 x y) = decide (x.toNat < y.toNat) := by
  show (!(cmp64 x y).c) = _
  rw [cmp64_c, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem cond_cs (x y : BitVec 64) : ConditionHolds .CS (cmp64 x y) = decide (y.toNat ≤ x.toNat) :=
  cmp64_c x y

theorem cond_eq (x y : BitVec 64) : ConditionHolds .EQ (cmp64 x y) = decide (x = y) := cmp64_z x y

end Q772
end

section
-- module Solutions.Q809L.Q772.CopyAlu
/-!
# q772: more register instructions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem x_subShift (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (a : Nat) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL a) (st e R V M pc ps)
      = st e (R.write d (R.read n - R.read m <<< (a % 64))) V M (pc + 4#64) ps := by
  have s : shiftVal .W64 (R.read m) .LSL a = R.read m <<< (a % 64) := rfl
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, s, evalAddSub, awc_sub,
    Bool.false_eq_true, if_false, if_true, wr64 hd, adv]

/-! ## Alignment arithmetic -/

end Q772
end

section
-- module Solutions.Q809L.Q783.ChWrapExec
/-!
# q783: lockstep execution across calls (two traces related by `ctTraceEquiv`)

`Reach2 k s₀ S Q`: as q772's `Reach`, but the two runs may have different traces, related by
`ctTraceEquiv`. A segment of code inside the caller's frame is executed with q772's `Reach`
against a *fake* stop state `fk S tpc` (the start state with `x30 := tpc`), which stops at the
segment's end `tpc` (`Reach2.seg`); a callee is crossed with its `CtCallOut` (`Reach2.call`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

theorem Path.append {prog : Program} {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h : Path prog stop s t a) (g : RunTo prog stop t u b) : RunTo prog stop s u (a ++ b) := by
  induction h with
  | refl _ => exact g
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step hc hs (ih g)

theorem Path.mono {prog : Program} {P P' : State → Prop} {s t : State} {a : List Effect}
    (h : Path prog P s t a) (hm : ∀ u, P' u → P u) : Path prog P' s t a := by
  induction h with
  | refl _ => exact .refl _
  | step hc hs _ ih => exact .step (fun h => hc (hm _ h)) hs ih

/-- A run to `P` whose non-final states are not `P'` is a path for `P'`. -/
theorem path_of_runTo {prog : Program} {P P' : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo prog P s t a) (hm : ∀ u, ¬ P u → u.status = .Running → ¬ P' u) :
    Path prog P' s t a := by
  induction h with
  | here _ => exact .refl _
  | step hc hs _ ih => exact .step (hm _ hc (step_running hs)) hs ih

theorem ctTraceEquiv_append {a a' b b' : List Effect} (h1 : ctTraceEquiv a a')
    (h2 : ctTraceEquiv b b') : ctTraceEquiv (a ++ b) (a' ++ b') := by
  obtain ⟨t, ht, ht'⟩ := h1
  obtain ⟨u, hu, hu'⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht hu, app _ _ _ _ ht' hu'⟩

variable {k : State → State} {s₀ S T : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach2.of_reach (h : Reach k s₀ S Q) : Reach2 k s₀ S Q := by
  intro hs
  obtain ⟨tr, S', hr, hc, hq⟩ := h hs
  exact ⟨fun _ => tr, S', hr, ctTraceEquiv_of_clean hc, hq⟩

theorem nstop_callStop {t u : State} (h : CallStop t u) : NStop t u := Or.inl h

/-- Prefix paths (not stopping at `NStop`) before a `Reach2`. -/
theorem Reach2.path {tr : Bool → List Effect}
    (hp : ∀ b, Path (kernelProgram k) (NStop (s₀ b)) (S b) (T b) (tr b))
    (he : ctTraceEquiv (tr false) (tr true)) (hT : ∀ b, (T b).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach2 k s₀ T Q) : Reach2 k s₀ S Q := by
  intro _
  obtain ⟨tr', S', hr, hc, hq⟩ := h hT
  refine ⟨fun b => tr b ++ tr' b, S', fun b => ⟨?_, ?_⟩, ctTraceEquiv_append he hc, hq⟩
  · exact ((hp b).mono (fun _ h => nstop_callStop h)).append (hr b).1
  · exact (hp b).append (hr b).2

theorem runTo_stop {prog : Program} {P : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo prog P s t a) : P t := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

/-- Exists a run from a demonic reachability. -/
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

/-- Crossing a call with its `CtCallOut` contract. -/
theorem Reach2.call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P) (C : Bool → State)
    (hpc : ∀ b, (C b).pc = entry) (hrun : ∀ b, (C b).status = .Running)
    (himg : ∀ b, ImageLoaded (C b)) (hns : ∀ b, ¬ CallStop (C b) (C b))
    (hpre : ∀ b, EnvOk (C b) ∧ (C b).dit = true ∧ (C b).sp.toNat % 16 = 0 ∧
      (C b).regs.read 30 ∈ returnSites entry ∧ Pre p (C b))
    (hlow : LowEq (secIn p) (C false) (C true))
    (hin : ∀ b, (C b).sp.toNat < (s₀ b).sp.toNat)
    (h : ∀ R : Bool → State, (∀ b, ImageLoaded (R b)) → (∀ b, CallStop (C b) (R b)) →
      (∃ w, LowEq (secOut p w (C false) (R false)) (R false) (R true) ∧
        ∀ b, EnvKept (C b) (R b) ∧ (R b).dit = (C b).dit ∧ Post p w (C b) (R b)) →
      (∀ b, (R b).sp.toNat ≤ (s₀ b).sp.toNat) ∧ Reach2 k s₀ R Q) :
    Reach2 k s₀ C Q := by
  have pre2 : ∀ b, (fun p s => EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧
      s.regs.read 30 ∈ returnSites entry ∧ Pre p s) p (C b) := hpre
  -- a run of each
  have ex : ∀ b, ∃ t a, RunTo (kernelProgram k) (CallStop (C b)) (C b) t a := by
    intro b
    exact runTo_of_reaches ((hc.1 p (C b) (C b) (hpc b) (hrun b) (himg b) (himg b) (hns b) (hns b)
      (pre2 b) (pre2 b) (lowEq_refl _ _)).1)
  obtain ⟨R, a, hR⟩ : ∃ (R : Bool → State) (a : Bool → List Effect),
      ∀ b, RunTo (kernelProgram k) (CallStop (C b)) (C b) (R b) (a b) := by
    obtain ⟨t1, a1, r1⟩ := ex false
    obtain ⟨t2, a2, r2⟩ := ex true
    refine ⟨fun b => bif b then t2 else t1, fun b => bif b then a2 else a1, fun b => ?_⟩
    cases b
    · exact r1
    · exact r2
  obtain ⟨heq, i1, i2, w, hl, hp1, hp2⟩ := (hc.1 p (C false) (C true) (hpc false) (hrun false)
    (himg false) (himg true) (hns false) (hns true) (pre2 false) (pre2 true) hlow).2
    (R false) (R true) (a false) (a true) (hR false) (hR true)
  have hpost : ∀ b, EnvKept (C b) (R b) ∧ (R b).dit = (C b).dit ∧ Post p w (C b) (R b) := by
    intro b; cases b
    · exact hp1
    · exact hp2
  have himgR : ∀ b, ImageLoaded (R b) := by
    intro b; cases b
    · exact i1
    · exact i2
  obtain ⟨hspR, hcont⟩ := h R himgR (fun b => runTo_stop (hR b)) ⟨w, hl, hpost⟩
  refine Reach2.path (T := R) (tr := a) (fun b => ?_) heq hspR hcont
  have hn := hc.2 p (C b) (hpc b) (hrun b) (himg b) (hns b) (pre2 b) _ _ (hR b)
  refine path_of_runTo hn (fun u hu hru => ?_)
  have hle : u.sp.toNat ≤ (C b).sp.toNat :=
    Nat.le_of_not_lt (fun h => hu (Or.inr (Or.inl h)))
  rintro ((⟨-, -, e⟩ | ⟨c, e⟩ | ⟨c, e⟩) | h | h)
  · rw [e] at hle; have := hin b; omega
  · rw [hru] at e; cases e
  · rw [hru] at e; cases e
  · have := hin b; omega
  · exact hu (Or.inr (Or.inr h))

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapFun
/-!
# q783: splitting ChaCha20 at a multiple of 64 bytes, and `readBytes`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

namespace Q783

theorem range_add' (a b : Nat) : List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

theorem flatMap_congr' {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      flatMap_congr' (fun y hy => h y (by simp [hy]))]

theorem chacha_split (key nonce : List (BitVec 8)) (ctr : BitVec 32) (a b : List (BitVec 8))
    (ha : a.length % 64 = 0) :
    chacha20Encrypt key ctr nonce (a ++ b) =
      chacha20Encrypt key ctr nonce a ++
        chacha20Encrypt key (ctr + BitVec.ofNat 32 (a.length / 64)) nonce b := by
  obtain ⟨m, hm⟩ : ∃ m, a.length = 64 * m := ⟨a.length / 64, by omega⟩
  have e1 : ((a ++ b).length + 63) / 64 = m + (b.length + 63) / 64 := by
    rw [List.length_append, hm]; omega
  have e2 : (a.length + 63) / 64 = m := by rw [hm]; omega
  have e3 : a.length / 64 = m := by rw [hm]; omega
  unfold chacha20Encrypt
  rw [e1, e2, e3, range_add', List.flatMap_append]
  congr 1
  · refine flatMap_congr' (fun j hj => ?_)
    have hj' : j < m := List.mem_range.mp hj
    congr 1
    rw [List.drop_append_of_le_length (by omega)]
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · rw [List.flatMap_map]
    refine flatMap_congr' (fun j _ => ?_)
    have h1 : ((a ++ b).drop (64 * (m + j))).take 64 = (b.drop (64 * j)).take 64 := by
      rw [show 64 * (m + j) = a.length + 64 * j by rw [hm, Nat.mul_add], ← List.drop_drop,
        List.drop_left]
    have h2 : ctr + BitVec.ofNat 32 (m + j) = ctr + BitVec.ofNat 32 m + BitVec.ofNat 32 j := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    show xorBytes (((a ++ b).drop (64 * (m + j))).take 64)
        (chacha20Block key (ctr + BitVec.ofNat 32 (m + j)) nonce) = _
    rw [h1, h2]

theorem readBytes_add (m : Memory) (a : BitVec 64) (x y : Nat) :
    readBytes m a (x + y) = readBytes m a x ++ readBytes m (a + BitVec.ofNat 64 x) y := by
  unfold readBytes
  rw [range_add', List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left (fun j _ => ?_)
  simp only [Function.comp, BitVec.ofNat_add, BitVec.add_assoc]

theorem readBytes_len (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

theorem HiKeep.refl (r : RegFile) : HiKeep r r := fun _ _ _ _ => rfl

theorem HiKeep.w {r r' : RegFile} (h : HiKeep r r') (d : BitVec 5) (v : BitVec 64)
    (hd : d.toNat ≤ 24 ∨ d.toNat = 30 ∨ d.toNat = 29) : HiKeep r (r'.write d v) := by
  intro i h1 h2 h3
  rw [read_write_q809l, if_neg (by rintro rfl; omega)]
  exact h i h1 h2 h3

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem toNat_sub' (x : BitVec 64) (c : Nat) (hc : c ≤ x.toNat) :
    (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  have := toNat_sub_add_q809l x c 0 hc (Nat.zero_le _)
  rwa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at this

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapCall
/-!
# q783: one chunk, a call of `ChaCha20_ctr32_nohw` or `ChaCha20_ctr32_neon`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) (m : Secrets.Sub S T) :
    LowEq T s₁ s₂ := by
  obtain ⟨a, b, c, d, e, f, g, rest⟩ := h
  exact ⟨fun i hi => a i (fun x => hi (m.1 i x)), fun i hi => b i (fun x => hi (m.2.1 i x)),
    fun i hi => c i (fun x => hi (m.2.2.1 i x)), fun hi => d (fun x => hi (m.2.2.2.1 x)), e, f,
    fun x hx => g x (fun y => hx (m.2.2.2.2 x y)), rest⟩

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

theorem wrote_of_post {fp : BitVec 64 → Prop} {s₀ s : State} (h1 : MemFrame fp s₀ s)
    (h2 : PermKept (fun _ => True) s₀ s) : Wrote fp s₀.mem s.mem :=
  ⟨fun a => (h2 a trivial).1, fun a => (h2 a trivial).2, fun a ha => (h1 a ha).2.2⟩

theorem toNat_off {x : BitVec 64} {n off : Nat} (h : x.toNat + n ≤ 2 ^ 64) (ho : off < n) :
    (x + BitVec.ofNat 64 off).toNat = x.toNat + off := toNat_add_of_q809l x off (by omega)

theorem inbuf_sub {x a : BitVec 64} {n off c : Nat} (h : x.toNat + n ≤ 2 ^ 64) (hc : off + c ≤ n)
    (hc0 : 0 < c) (ha : InBuf (x + BitVec.ofNat 64 off, c) a) : InBuf (x, n) a := by
  have e := toNat_off (off := off) h (by omega)
  have ha' : (x + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
      a.toNat < (x + BitVec.ofNat 64 off).toNat + c := ha
  show x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + n
  omega

variable {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem stack_mono (F : Facts p sp0 E) {a : BitVec 64}
    (h : stackBelow p.stackLo (sp0 - 0x70#64) a) : stackBelow p.stackLo sp0 a := by
  have := F.lo
  have e : (sp0 - 0x70#64).toNat = sp0.toNat - 0x70 := toNat_sub' sp0 0x70 (by omega)
  unfold stackBelow at h ⊢
  rw [e] at h
  omega

theorem frameKept_of_wrote (F : Facts p sp0 E) {A : BitVec 64 → Prop} {m m' : Memory}
    (w : Wrote A m m') (hA : ∀ a, sp0.toNat - 0x70 ≤ a.toNat → a.toNat < sp0.toNat →
      ¬ (sp0.toNat - 0x50 ≤ a.toNat ∧ a.toNat < sp0.toNat - 0x4c) → ¬ A a) :
    FrameKept sp0 m m' := fun a h1 h2 h3 => w.rd a (hA a h1 h2 h3)

theorem fk_byte (F : Facts p sp0 E) {m m' : Memory} (h : FrameKept sp0 m m') (c j : Nat)
    (hc : c ≤ 0x70) (hj : j < c) (hn : 0x50 < c - j ∨ c - j ≤ 0x4c) :
    m'.read8 (sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 j) =
      m.read8 (sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
  have := F.lo
  have e := toNat_sub_add_q809l sp0 c j (by omega) (by omega)
  exact h _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)

theorem read64_fk (F : Facts p sp0 E) {m m' : Memory} (h : FrameKept sp0 m m') (c : Nat)
    (hc : c ≤ 0x40) (h8 : 8 ≤ c) :
    m'.read64 (sp0 - BitVec.ofNat 64 c) = m.read64 (sp0 - BitVec.ofNat 64 c) := by
  refine read64_congr_q809l (P := fun a => ∃ j, j < 8 ∧ a = sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 j)
    (fun a ⟨j, hj, e⟩ => by rw [e]; exact fk_byte F h c j (by omega) (by omega) (by omega)) _
    (fun i hi => ⟨i, hi, rfl⟩)

theorem saveOk_fk (F : Facts p sp0 E) {S : State} {m m' : Memory} (h : FrameKept sp0 m m')
    (hs : SaveOk sp0 S m) : SaveOk sp0 S m' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hs
  exact ⟨(read64_fk F h 0x40 (by omega) (by omega)).trans a1,
    (read64_fk F h 0x38 (by omega) (by omega)).trans a2,
    (read64_fk F h 0x30 (by omega) (by omega)).trans a3,
    (read64_fk F h 0x28 (by omega) (by omega)).trans a4,
    (read64_fk F h 0x20 (by omega) (by omega)).trans a5,
    (read64_fk F h 0x18 (by omega) (by omega)).trans a6,
    (read64_fk F h 0x10 (by omega) (by omega)).trans a7,
    (read64_fk F h 0x8 (by omega) (by omega)).trans a8⟩

theorem nc_fk (F : Facts p sp0 E) {m m' : Memory} (h : FrameKept sp0 m m') :
    readBytes m' (sp0 - 0x4c#64) 12 = readBytes m (sp0 - 0x4c#64) 12 :=
  readBytes_congr_q809l (fun j hj => fk_byte F h 0x4c j (by omega) (by omega) (by omega))

theorem kc_fk (F : Facts p sp0 E) {m m' : Memory} (h : FrameKept sp0 m m') :
    readBytes m' (sp0 - 0x70#64) 32 = readBytes m (sp0 - 0x70#64) 32 :=
  readBytes_congr_q809l (fun j hj => fk_byte F h 0x70 j (by omega) (by omega) (by omega))

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapChunk
/-!
# q783: crossing one chunk's call
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State} {k : State → State}

theorem argsAt5 (s : State) (a0 a1 a2 a3 a4 : BitVec 64) (h0 : s.regs.read 0 = a0)
    (h1 : s.regs.read 1 = a1) (h2 : s.regs.read 2 = a2) (h3 : s.regs.read 3 = a3)
    (h4 : s.regs.read 4 = a4) : ArgsAt s [a0, a1, a2, a3, a4] := by
  refine ⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp; omega)⟩
  rcases i with _ | _ | _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · simp at hi; omega

theorem bv5_small (i : BitVec 5) (h : i.toNat < 5 ∨ i.toNat = 30) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 30#5 := by
  bv_omega

theorem Inv.img {X : Bool → State} {keyp : BitVec 64} {off : Nat} {ra : BitVec 64}
    (hE : Ctx p sp0 E ra) (I : Inv p sp0 E X keyp off) (b : Bool) : ImageLoaded (X b) := by
  have F := hE.facts_q809l
  refine imageLoaded_of (hE.img b) (I.wr b) (fun a ha => ?_) (fun a ha => ?_)
  · rcases ha with h | h
    · exact fun g => F.gotOut a h (Q794.got_frozen a g)
    · exact fun g => (F.stk b a h).2 (Q794.got_img a g)
  · rcases ha with h | h
    · exact F.rwOut b a h
    · exact (F.stk b a h).1

/-- One chunk: the call of a `ChaCha20_ctr32_*` from `C` (at the callee's entry), continuing
after its return with the invariant for `off + c` bytes. -/
theorem Reach2.chunk {C : Bool → State} {ra : BitVec 64} {Q : (Bool → State) → Prop}
    {entry rs keyp : BitVec 64} {X : Nat → Prop} (hc : CalleeOk k entry X)
    (hE : Ctx p sp0 E ra) {off c : Nat} {cw : BitVec 32} (I : Inv p sp0 E C keyp off)
    (hpc : ∀ b, (C b).pc = entry) (hrs : ∀ b, (C b).regs.read 30 = rs)
    (hrsE : rs ∈ returnSites entry) (hent : rs ≠ entry)
    (hx0 : ∀ b, (C b).regs.read 0 = p.arg.out + BitVec.ofNat 64 off)
    (hx1 : ∀ b, (C b).regs.read 1 = p.arg.inp + BitVec.ofNat 64 off)
    (hx2 : ∀ b, (C b).regs.read 2 = len64 c)
    (hx3 : ∀ b, (C b).regs.read 3 = keyp)
    (hx4 : ∀ b, (C b).regs.read 4 = sp0 - 0x50#64)
    (hX : X c) (hc0 : 0 < c) (hcn : off + c ≤ p.arg.n) (hcw : cw.toNat + (c + 63) / 64 ≤ 2 ^ 32)
    (hrd : ∀ b, readLe (C b).mem (sp0 - 0x50#64) 4 = cw.toNat)
    (hcnt : p.arg.ctr + BitVec.ofNat 32 (off / 64) = cw) (hoff : off % 64 = 0)
    (h : ∀ R : Bool → State, Inv p sp0 E R keyp (off + c) → (∀ b, (R b).pc = rs) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (R b).regs.read i = (C b).regs.read i) →
      Reach2 k E R Q) :
    Reach2 k E C Q := by
  have F := hE.facts_q809l
  have hlo := F.lo
  have hn := F.hn
  have hiB := F.inpB
  have hoB := F.outB
  have hoN : off < p.arg.n := by omega
  have eF : (sp0 - 0x70#64).toNat = sp0.toNat - 0x70 := toNat_sub' sp0 0x70 (by omega)
  have e50 : (sp0 - 0x50#64).toNat = sp0.toNat - 0x50 := toNat_sub' sp0 0x50 (by omega)
  have eO := toNat_off F.outB hoN
  have eI := toNat_off F.inpB hoN
  have chO : ∀ a, InBuf (p.arg.out + BitVec.ofNat 64 off, c) a → InBuf (p.arg.out, p.arg.n) a :=
    fun a h => inbuf_sub F.outB hcn hc0 h
  have chI : ∀ a, InBuf (p.arg.inp + BitVec.ofNat 64 off, c) a → InBuf (p.arg.inp, p.arg.n) a :=
    fun a h => inbuf_sub F.inpB hcn hc0 h
  -- frame bytes
  have frRw : ∀ b (a : BitVec 64), sp0.toNat - 0x70 ≤ a.toNat → a.toNat < sp0.toNat →
      IsRw (C b).mem a := fun b a h1 h2 =>
    (I.wr b).isRw (F.stk b a (frame_stack_q809l F h1 h2).1).1
  have notBelowF : ∀ a, ¬ stackBelow p.stackLo sp0 a → ¬ stackBelow p.stackLo (sp0 - 0x70#64) a :=
    fun a h h' => h (stack_mono F h')
  -- the key pointer
  have kB : keyp.toNat + 32 ≤ 2 ^ 64 := by
    rcases I.keyp with e | e <;> rw [e]
    · exact F.keyB
    · rw [eF]; have := sp0.isLt; omega
  have kIn : ∀ a, InBuf (keyp, 32) a → (InBuf (p.arg.key, 32) a ∧ keyp = p.arg.key) ∨
      (sp0.toNat - 0x70 ≤ a.toNat ∧ a.toNat < sp0.toNat - 0x50) := by
    intro a ha
    rcases I.keyp with e | e
    · exact Or.inl ⟨e ▸ ha, e⟩
    · right; have ha' : keyp.toNat ≤ a.toNat ∧ a.toNat < keyp.toNat + 32 := ha
      rw [e, eF] at ha'; omega
  have q_def : cq p sp0 keyp off c cw = ⟨calleeSec p sp0, p.stackLo,
    ⟨p.arg.out + BitVec.ofNat 64 off, p.arg.inp + BitVec.ofNat 64 off, c, keyp, sp0 - 0x50#64, cw⟩⟩ := rfl
  unfold CalleeOk PlainCall CtCall at hc
  refine Reach2.call hc (cq p sp0 keyp off c cw) C hpc I.run (I.img hE) (fun b => ?_)
    (fun b => ?_) ?_ (fun b => ?_) ?_
  · rintro (⟨-, h1, -⟩ | ⟨_, e⟩ | ⟨_, e⟩)
    · rw [hpc b, hrs b] at h1; exact hent h1.symm
    · rw [I.run b] at e; cases e
    · rw [I.run b] at e; cases e
  · refine ⟨Q794.envOk_of (hE.env b) (I.tp b) (fun a _ => ⟨(I.wr b).perm a, (I.wr b).vm a⟩)
      (fun a ha => (I.wr b).rd a (fun h => by
        rcases h with h | h
        · exact hE.facts_q809l.gotOut a h (Q794.vmlock_frozen a ha)
        · exact (hE.facts_q809l.stk b a h).2 (Q794.frozen_img a (Q794.vmlock_frozen a ha)))),
      I.dit b, by rw [I.sp b, eF]; have := hE.al; omega, by rw [hrs b]; exact hrsE,
      ⟨?_, ?_⟩⟩
    · refine ⟨argsAt5 _ _ _ _ _ _ (hx0 b) (hx1 b) (hx2 b) (hx3 b) (hx4 b), by show 5 ≤ 8; omega,
        by show 5 ≤ 5; omega, by show 5 ≤ 8; omega,
        fun i hi h => by have h5 : i.toNat < 5 := hi; have := h.2.1; omega, fun h => h.2.2 rfl, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      · intro x hx
        simp only [ctrShape, cq, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨by show c < 2 ^ 64; omega, by show _ + c ≤ _; rw [eI]; omega⟩
        · exact ⟨by show 32 < 2 ^ 64; omega, kB⟩
        · exact ⟨by show 16 < 2 ^ 64; omega, by show _ + 16 ≤ _; rw [e50]; have := sp0.isLt; omega⟩
        · exact ⟨by show c < 2 ^ 64; omega, by show _ + c ≤ _; rw [eO]; omega⟩
      · intro x hx a ha
        simp only [ctrShape, cq, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact Wrote.readable_q809l (I.wr b) (F.rdInp b a (chI a ha))
        · rcases kIn a ha with ⟨h1, -⟩ | h1
          · exact Wrote.readable_q809l (I.wr b) (F.rdKey b a h1)
          · exact isReadable_of_rw (frRw b a h1.1 (by omega))
        · have ha' : (sp0 - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (sp0 - 0x50#64).toNat + 16 := ha
          rw [e50] at ha'
          exact isReadable_of_rw (frRw b a (by omega) (by omega))
      · intro x hx a ha
        simp only [ctrShape, cq, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact (I.wr b).isRw (F.rwOut b a (chO a ha))
      · intro x hx a ha
        rw [I.sp b]
        simp only [ctrShape, cq, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact notBelowF a (F.nsInp a (chI a ha))
        · rcases kIn a ha with ⟨h1, -⟩ | h1
          · exact notBelowF a (F.nsKey a h1)
          · exact (frame_stack_q809l F h1.1 (by omega)).2
        · have ha' : (sp0 - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (sp0 - 0x50#64).toNat + 16 := ha
          rw [e50] at ha'
          exact (frame_stack_q809l F (by omega) (by omega)).2
        · exact notBelowF a (F.nsOut a (chO a ha))
      · intro x hx a ha
        simp only [ctrShape, cq, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        exact F.gotOut a (chO a ha)
      · refine ⟨?_, ?_, ?_⟩
        · show p.stackLo.toNat + 1024 ≤ (C b).sp.toNat
          rw [I.sp b, eF]; omega
        · rw [I.sp b, eF]; have := F.sp48; omega
        · intro a ha
          rw [I.sp b] at ha
          have hs := stack_mono F ha
          exact ⟨(I.wr b).isRw (F.stk b a hs).1, (F.stk b a hs).2⟩
    · refine ⟨hX, hcw, hrd b, ?_⟩
      rcases hE.sod with e | d
      · left; show p.arg.out + _ = p.arg.inp + _; rw [show p.arg.out = p.arg.inp from e]
      · right; intro a h1 h2; exact d a (chO a h1) (chI a h2)
  · obtain ⟨lr, rest⟩ := I.low
    refine ⟨fun i hi => ?_, rest⟩
    by_cases hs : (Sloop p sp0).regs i
    · have : i.toNat < 5 ∨ i.toNat = 30 := Classical.byContradiction fun hc' =>
        hi ⟨hs, by omega, by omega⟩
      rcases bv5_small i this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx3 false).trans (hx3 true).symm
      · exact (hx4 false).trans (hx4 true).symm
      · exact (hrs false).trans (hrs true).symm
    · exact lr i hs
  · rw [I.sp b, eF, hE.sp b]; omega
  · intro R himgR hcs ⟨w, hl, hpost⟩
    have post : ∀ b, AbiReturn (C b) (R b) ∧
        Wrote (fun a => InBuf (p.arg.out + BitVec.ofNat 64 off, c) a ∨
          stackBelow p.stackLo (sp0 - 0x70#64) a) (C b).mem (R b).mem ∧
        (R b).os = (C b).os ∧ (R b).tpidrEl0 = (C b).tpidrEl0 ∧ (R b).dit = (C b).dit ∧
        (BufDisjoint (p.arg.out + BitVec.ofNat 64 off, c) (keyp, 32) →
          BufDisjoint (p.arg.out + BitVec.ofNat 64 off, c) (sp0 - 0x50#64, 16) →
          readBytes (R b).mem (p.arg.out + BitVec.ofNat 64 off) c =
            chOut (cq p sp0 keyp off c cw).arg (sp0 - 0x50#64 + 4#64) (C b)) := by
      intro b
      obtain ⟨-, hd, ⟨habi, hmf, hpk, hos, htp, -⟩, hf⟩ := hpost b
      refine ⟨habi, ?_, hos, htp, hd, hf⟩
      refine (wrote_of_post hmf hpk).mono (fun a ha => ?_)
      rcases ha with ⟨x, hx, hxa⟩ | h
      · simp only [ctrShape, cq, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact Or.inl hxa
      · rw [I.sp b] at h; exact Or.inr h
    have keep : ∀ b (a : BitVec 64), ¬ InBuf (p.arg.out + BitVec.ofNat 64 off, c) a →
        ¬ stackBelow p.stackLo (sp0 - 0x70#64) a → (R b).mem.read8 a = (C b).mem.read8 a :=
      fun b a h1 h2 => (post b).2.1.rd a (fun h => h.elim h1 h2)
    have fk : ∀ b, FrameKept sp0 (C b).mem (R b).mem := fun b =>
      frameKept_of_wrote F (post b).2.1 (fun a h1 h2 _ hc => hc.elim
        (fun h => F.nsOut a (chO a h) (frame_stack_q809l F h1 h2).1) (fun h => (frame_stack_q809l F h1 h2).2 h))
    have abi := fun b => (post b).1
    have splitI : ∀ m : Memory, readBytes m (p.arg.inp + BitVec.ofNat 64 off) (p.arg.n - off) =
        readBytes m (p.arg.inp + BitVec.ofNat 64 off) c ++
          readBytes m (p.arg.inp + BitVec.ofNat 64 (off + c)) (p.arg.n - (off + c)) := by
      intro m
      rw [show p.arg.n - off = c + (p.arg.n - (off + c)) by omega, readBytes_add,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    have inpC : ∀ b, readBytes (C b).mem (p.arg.inp + BitVec.ofNat 64 off) c =
          readBytes (E b).mem (p.arg.inp + BitVec.ofNat 64 off) c ∧
        readBytes (C b).mem (p.arg.inp + BitVec.ofNat 64 (off + c)) (p.arg.n - (off + c)) =
          readBytes (E b).mem (p.arg.inp + BitVec.ofNat 64 (off + c)) (p.arg.n - (off + c)) := by
      intro b
      have := I.inp b
      rw [splitI, splitI] at this
      exact List.append_inj this (by rw [readBytes_len, readBytes_len])
    refine ⟨fun b => ?_, h R ⟨fun b => (abi b).1, fun b => ((post b).2.2.2.2.1).trans (I.dit b),
      fun b => ((abi b).2.2.1).trans (I.sp b), fun b => (I.wr b).trans_q809l ((post b).2.1.mono
        (fun a h => h.elim (fun h => Or.inl (chO a h)) (fun h => Or.inr (stack_mono F h)))),
      fun b => (post b).2.2.1.trans (I.os b), fun b => (post b).2.2.2.1.trans (I.tp b),
      fun b i h1 h2 => ((abi b).2.2.2.1 i (by omega) (by omega)).trans (I.hi b i h1 h2),
      fun b i h1 h2 => ((abi b).2.2.2.2 i h1 h2).trans (I.vlo b i h1 h2),
      fun b => saveOk_fk F (fk b) (I.save b),
      fun b => ((abi b).2.2.2.1 29 (by decide) (by decide)).trans (I.r29 b),
      fun b => ((abi b).2.2.2.1 19 (by decide) (by decide)).trans (I.r19 b),
      fun b => (nc_fk F (fk b)).trans (I.nc b), fun b hd => ?_, fun b => ?_, fun b hd => ?_,
      I.keyp, ?_, hcn⟩ (fun b => (abi b).2.1.trans (hrs b))
      (fun b i h1 h2 => (abi b).2.2.2.1 i h1 h2)⟩
    · rw [(abi b).2.2.1, I.sp b, eF, hE.sp b]; omega
    · -- key
      rcases I.keyp with e | e
      · rw [← I.key b hd]
        subst e
        refine readBytes_congr_q809l (fun j hj => keep b _ (fun hc => ?_) ?_)
        · exact hd _ (chO _ hc) (inbuf_off_q809l kB hj)
        · exact notBelowF _ (F.nsKey _ (inbuf_off_q809l kB hj))
      · rw [← I.key b hd, e]; exact kc_fk F (fk b)
    · -- input
      rw [← (inpC b).2]
      refine readBytes_congr_q809l (fun j hj => keep b _ (fun hc => ?_) ?_)
      · have hin : InBuf (p.arg.inp, p.arg.n)
            (p.arg.inp + BitVec.ofNat 64 (off + c) + BitVec.ofNat 64 j) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inbuf_off_q809l F.inpB (by omega)
        rcases hE.sod with e | d
        · have hc' : (p.arg.out + BitVec.ofNat 64 off).toNat ≤ _ ∧ _ < (p.arg.out + BitVec.ofNat 64 off).toNat + c := hc
          have ea : (p.arg.inp + BitVec.ofNat 64 (off + c) + BitVec.ofNat 64 j).toNat =
              p.arg.inp.toNat + (off + c + j) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact toNat_add_of_q809l _ _ (by omega)
          have e' : p.arg.out = p.arg.inp := e
          rw [ea, eO, e'] at hc'
          omega
        · exact d _ (chO _ hc) hin
      · have hin : InBuf (p.arg.inp, p.arg.n)
            (p.arg.inp + BitVec.ofNat 64 (off + c) + BitVec.ofNat 64 j) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inbuf_off_q809l F.inpB (by omega)
        exact notBelowF _ (F.nsInp _ hin)
    · -- output
      have h1 : readBytes (R b).mem p.arg.out off = readBytes (C b).mem p.arg.out off := by
        refine readBytes_congr_q809l (fun j hj => keep b _ (fun hc => ?_) ?_)
        · have hc' : (p.arg.out + BitVec.ofNat 64 off).toNat ≤ _ ∧ _ < (p.arg.out + BitVec.ofNat 64 off).toNat + c := hc
          rw [eO, toNat_add_of_q809l _ _ (by omega)] at hc'
          omega
        · exact notBelowF _ (F.nsOut _ (inbuf_off_q809l F.outB (by omega)))
      have hdk : BufDisjoint (p.arg.out + BitVec.ofNat 64 off, c) (keyp, 32) := by
        intro a ha hb
        rcases kIn a hb with ⟨h, -⟩ | h
        · exact hd a (chO a ha) h
        · exact F.nsOut a (chO a ha) (frame_stack_q809l F h.1 (by omega)).1
      have hdn : BufDisjoint (p.arg.out + BitVec.ofNat 64 off, c) (sp0 - 0x50#64, 16) := by
        intro a ha hb
        have hb' : (sp0 - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (sp0 - 0x50#64).toNat + 16 := hb
        rw [e50] at hb'
        exact F.nsOut a (chO a ha) (frame_stack_q809l F (by omega) (by omega)).1
      have e4 : sp0 - 0x50#64 + 4#64 = sp0 - 0x4c#64 := by bv_omega
      rw [readBytes_add, h1, I.outp b hd, (post b).2.2.2.2.2 hdk hdn]
      unfold chOut outSoFar
      simp only [cq]
      rw [I.key b hd, e4, I.nc b, (inpC b).1, readBytes_add (E b).mem p.arg.inp off c,
        chacha_split _ _ _ _ _ (by rw [readBytes_len]; exact hoff), readBytes_len, hcnt]
    · refine lowEq_mono hl ⟨fun i h => h.elim (fun h => h.1) (fun h => Or.inl (by omega)),
        fun i h => h.elim id (fun h => Or.inr h), fun _ _ => trivial, fun _ => trivial,
        fun a h => h.elim id (fun h => h.elim (fun ⟨x, hx, hxa⟩ => ?_) (fun h => ?_))⟩
      · simp only [ctrShape, cq, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx; exact Or.inr (Or.inl (chO a hxa))
      · rw [I.sp false] at h; exact Or.inr (Or.inr (stack_mono F h))

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapSteps
/-!
# q783: instruction steps on explicit states `st (X b) R V M pc ps` against a stop `Fk`
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Execution of memory instructions on explicit states -/

section
variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem x_csel64 (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (c : CondCode) (v : BitVec 64) (h : (if ConditionHolds c ps then R.read n else R.read m) = v) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) (st e R V M pc ps)
      = st e (R.write d v) V M (pc + 4#64) ps := by
  subst h
  have p' : (st e R V M pc ps).pstate = ps := rfl
  simp only [execInstPure, execCondSelect, p', rr64 hn, rr64 hm]
  rw [wr64 hd, adv]

theorem x_subsReg (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read n - R.read m)) V M (pc + 4#64) (cmp64 (R.read n) (R.read m)) := by
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, sh0, evalAddSub, awc_sub,
    Bool.false_eq_true, if_false, if_true, wr64 hd, adv, setps]
  rfl

theorem x_movz32 (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) 0x0040#16 32) (st e R V M pc ps)
      = st e (R.write d 0x4000000000#64) V M (pc + 4#64) ps := by
  simp only [execInstPure, execMoveWide, wr64 hd, adv]; rfl

theorem x_bl (off : BitVec 64) :
    execInstPure (.bl off) (st e R V M pc ps) = st e (R.write 30 (pc + 4#64)) V M (pc + off) ps := rfl

end

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapTr
/-!
# q783: the frame invariant across the caller's own instructions
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E X : Bool → State}

theorem Inv.tw {ra keyp : BitVec 64} {off : Nat} (hE : Ctx p sp0 E ra)
    (I : Inv p sp0 E X keyp off) (R : Bool → RegFile) (M : Bool → Memory) (pc : BitVec 64)
    (ps : Bool → PState) (hR : ∀ b, HiKeep (X b).regs (R b))
    (h19 : ∀ b, (R b).read 19 = keyp) (h29 : ∀ b, (R b).read 29 = sp0 - 0x40#64)
    (hM : ∀ b, Wrote (CW sp0) (X b).mem (M b)) :
    Inv p sp0 E (tw X R M pc ps) keyp off := by
  have F := hE.facts_q809l
  have hlo := F.lo
  have e50 : (sp0 - 0x50#64).toNat = sp0.toNat - 0x50 := toNat_sub' sp0 0x50 (by omega)
  have cwS : ∀ a, CW sp0 a → stackBelow p.stackLo sp0 a := by
    intro a h
    have h' : (sp0 - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (sp0 - 0x50#64).toNat + 4 := h
    rw [e50] at h'
    exact (frame_stack_q809l F (by omega) (by omega)).1
  have fk : ∀ b, FrameKept sp0 (X b).mem (M b) := fun b =>
    frameKept_of_wrote F (hM b) (fun a h1 h2 h3 hc => by
      have h' : (sp0 - 0x50#64).toNat ≤ a.toNat ∧ a.toNat < (sp0 - 0x50#64).toNat + 4 := hc
      rw [e50] at h'
      exact h3 ⟨by omega, by omega⟩)
  have keepNS : ∀ b a, ¬ stackBelow p.stackLo sp0 a → (M b).read8 a = (X b).mem.read8 a :=
    fun b a h => (hM b).rd a (fun hc => h (cwS a hc))
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := I.low
  refine ⟨I.run, I.dit, I.sp, fun b => (I.wr b).trans_q809l ((hM b).mono (fun a h => Or.inr (cwS a h))),
    I.os, I.tp, fun b i h1 h2 => ((hR b) i h1 (by omega) (by omega)).trans (I.hi b i h1 h2),
    I.vlo, fun b => saveOk_fk F (fk b) (I.save b), h29, h19,
    fun b => (nc_fk F (fk b)).trans (I.nc b), fun b hd => ?_, fun b => ?_, fun b hd => ?_, I.keyp,
    ⟨fun i hi => ?_, lvl, lvh, fun h => (h trivial).elim, fun a => ?_, fun a => ?_, fun a ha => ?_,
      lsp, rfl, ltp, lfpsr, ldit, lexcl, lst, los⟩, I.off⟩
  · rcases I.keyp with e | e
    · rw [← I.key b hd]
      subst e
      exact readBytes_congr_q809l (fun j hj => keepNS b _ (F.nsKey _ (inbuf_off_q809l F.keyB hj)))
    · rw [← I.key b hd, e]; exact kc_fk F (fk b)
  · rw [← I.inp b]
    refine readBytes_congr_q809l (fun j hj => keepNS b _ (F.nsInp _ ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inbuf_off_q809l F.inpB (by have := I.off; omega)
  · rw [← I.outp b hd]
    exact readBytes_congr_q809l (fun j hj => keepNS b _ (F.nsOut _ (inbuf_off_q809l F.outB (by have := I.off; omega))))
  · have hi' : 24 < i.toNat ∧ i.toNat ≠ 29 ∧ i.toNat ≠ 30 := by
      simp only [Sloop] at hi; omega
    show (R false).read i = (R true).read i
    rw [hR false i hi'.1 hi'.2.1 hi'.2.2, hR true i hi'.1 hi'.2.1 hi'.2.2]
    exact lr i hi
  · show (M false).perm a = (M true).perm a
    rw [(hM false).perm, (hM true).perm]; exact lperm a
  · show (M false).vmMeta a = (M true).vmMeta a
    rw [(hM false).vm, (hM true).vm]; exact lvm a
  · show (M false).read8 a = (M true).read8 a
    have hs : ¬ stackBelow p.stackLo sp0 a := fun h => ha (Or.inr (Or.inr h))
    rw [keepNS false a hs, keepNS true a hs]; exact lmem a ha


theorem tw_self {pc : BitVec 64} (hpc : ∀ b, (X b).pc = pc) :
    X = tw X (fun b => (X b).regs) (fun b => (X b).mem) pc (fun b => (X b).pstate) := by
  funext b
  simp only [tw, st]
  rw [← hpc b]

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapExit
/-!
# q783: the epilogue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem rd_eq (r : RegFile) (i : BitVec 5) (v : BitVec 64) : (r.write i v).read i = v := by
  rw [read_write_q809l, if_pos rfl]

theorem rd_eq' (r : RegFile) (i j : BitVec 5) (v : BitVec 64) (h : j = i) :
    (r.write i v).read j = v := by
  rw [read_write_q809l, if_pos h]

theorem al16' (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0b1111#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem ex_ldpsp (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (d1 d2 : BitVec 5) (off ea v1 v2 : BitVec 64)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hal : (e.sp &&& 0b1111#64) = 0#64) (hea : e.sp + off = ea)
    (hr1 : M.canRead ea 8 = true) (hr2 : M.canRead (ea + 8#64) 8 = true)
    (hv1 : M.read64 ea = v1) (hv2 : M.read64 (ea + 8#64) = v2) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) (st e R V M pc ps)
      = st e ((R.write d1 v1).write d2 v2) V M (pc + 4#64) ps := by
  have hr : (st e R V M pc ps).readReg64 .sp = e.sp := rfl
  have hev : evalAddrMode (st e R V M pc ps) (.Offset .sp off) = (ea, none) := by
    simp only [evalAddrMode, hr, hea]
  have hal' : checkAddrSPAligned (st e R V M pc ps) (.Offset .sp off) = true := by
    show ((e.sp &&& 0b1111#64) == 0#64) = true
    rw [hal]; rfl
  have c1 : (st e R V M pc ps).mem.canRead ea 8 = true := hr1
  have c2 : (st e R V M pc ps).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ a : BitVec 64, (st e R V M pc ps).mem.readSized .X64 false a = M.read64 a :=
    fun _ => rfl
  simp only [execInstPure, execLdp, hal', hev, MemWidth.bytes, c1, c2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, rs, hv1, hv2]
  rw [wr64 h1, ← writeReg64_st _ _ _ _ _ _ _ h2]
  rfl

theorem ef_ldpsp (s s' : State) (d1 d2 : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : (s.sp &&& 0b1111#64) = 0#64) (hea : s.sp + off = ea)
    (hr1 : s.mem.canRead ea 8 = true) (hr2 : s.mem.canRead (ea + 8#64) 8 = true) :
    instEffects s s' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead ea 8, .memRead (ea + 8#64) 8] := by
  have hr : s.readReg64 .sp = s.sp := rfl
  have hev : evalAddrMode s (.Offset .sp off) = (ea, none) := by
    simp only [evalAddrMode, hr, hea]
  have hal' : checkAddrSPAligned s (.Offset .sp off) = true := by
    show ((s.sp &&& 0b1111#64) == 0#64) = true
    rw [hal]; rfl
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal', hev,
    pairMemWidth, MemWidth.bytes, hr1, hr2, Bool.not_true, Bool.false_eq_true, if_false,
    Bool.and_self]

theorem addc64' (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem x_addsp (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp 0x070#12 false) (st e R V M pc ps)
      = st { e with sp := e.sp + 0x70#64 } R V M (pc + 4#64) ps := by
  have r : (st e R V M pc ps).readReg .W64 .sp = e.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64']
  rfl

theorem wAddSp {k : State → State} {Fk X : Bool → State} {Q : (Bool → State) → Prop}
    (o : Nat) {R : Bool → RegFile} {M : Bool → Memory} {pc : BitVec 64} {ps : Bool → PState}
    (hdec : decode (word o) = some (.addSubImm .W64 .ADD .sp .sp 0x070#12 false))
    (hX : ∀ b, (X b).status = .Running ∧ (X b).dit = true) (hc : ∀ b, Code (M b))
    (hra : ∀ b, pc ≠ (Fk b).regs.read 30)
    (hspf : ∀ b, ((X b).sp + 0x70#64).toNat ≤ (Fk b).sp.toNat)
    (h : Reach k Fk (tw (fun b => { X b with sp := (X b).sp + 0x70#64 }) R M (pc + 4#64) ps) Q)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k Fk (tw X R M pc ps) Q :=
  stepA pc o _ (fun b _ => tw (fun b => { X b with sp := (X b).sp + 0x70#64 }) R M (pc + 4#64) ps b)
    hdec ha ho h4 (by decide) rfl (fun _ _ => rfl) (fun b => ⟨hc b, (hX b).1, (hX b).2⟩)
    (fun _ => rfl) hra (fun b => x_addsp _ _ _ _ _ _) h (fun b _ => hspf b)

theorem exit_ok {ra keyp : BitVec 64} {X : Bool → State} (hE : Ctx p sp0 E ra)
    (H : AtExit p sp0 E X keyp) : Reach2 k E X (Qfin p E) := by
  have F := hE.facts_q809l
  have I := H.inv
  have hlo := F.lo
  have hX : ∀ b, (X b).status = .Running ∧ (X b).dit = true := fun b => ⟨I.run b, I.dit b⟩
  have hc : ∀ b, Code (X b).mem := fun b => code_of_loaded_q809l (I.img hE b)
  have hra : ∀ (pc : BitVec 64), 0x1004c0c ≤ pc.toNat → pc.toNat < 0x1004d34 →
      ∀ b, pc ≠ (E b).regs.read 30 := by
    intro pc h1 h2 b e
    have := ras_out_q809l _ (hE.hra b ▸ hE.ras)
    rw [← e] at this; omega
  have hal : ∀ b, ((X b).sp &&& 0b1111#64) = 0#64 := fun b => by
    rw [I.sp b]; apply al16'
    have := hE.al
    rw [toNat_sub' sp0 0x70 (by omega)]; omega
  have rw8 : ∀ b (c : Nat), 8 ≤ c → c ≤ 0x40 → ∀ j, j < 8 →
      IsRw (X b).mem (sp0 - BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
    intro b c h1 h2 j hj
    have e := toNat_sub_add_q809l sp0 c j (by omega) (by omega)
    exact (I.wr b).isRw (F.stk b _ (frame_stack_q809l F (by rw [e]; omega) (by rw [e]; omega)).1).1
  have cr : ∀ b (c : Nat), 8 ≤ c → c ≤ 0x40 → (X b).mem.canRead (sp0 - BitVec.ofNat 64 c) 8 = true :=
    fun b c h1 h2 => canRead_rw_q809l (rw8 b c h1 h2)
  have sv := fun b => I.save b
  rw [tw_self H.pc]
  refine Reach2.of_reach ?_
  refine wS_q809l 0x3d1c (.ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x60#64))
    [.memRead (sp0 - 0x10#64) 8, .memRead (sp0 - 0x10#64 + 8#64) 8] (by decide +kernel) hX hc
    (hra _ (by decide) (by decide))
    (fun b => ex_ldpsp _ _ _ _ _ _ _ _ _ (sp0 - 0x10#64) ((E b).regs.read 20#5) ((E b).regs.read 19#5)
      rfl rfl (hal b)
      (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega) (cr b 0x10 (by omega) (by omega))
      (by rw [show sp0 - 0x10#64 + 8#64 = sp0 - BitVec.ofNat 64 0x8 by bv_omega]
          exact cr b 0x8 (by omega) (by omega)) (sv b).2.2.2.2.2.2.1
      (by rw [show sp0 - 0x10#64 + 8#64 = sp0 - 0x8#64 by bv_omega]; exact (sv b).2.2.2.2.2.2.2))
    (fun b => ef_ldpsp _ _ _ _ _ _ (I.dit b) (hal b) (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega)
      (cr b 0x10 (by omega) (by omega))
      (by rw [show sp0 - 0x10#64 + 8#64 = sp0 - BitVec.ofNat 64 0x8 by bv_omega]
          exact cr b 0x8 (by omega) (by omega))) (clean_read2_q809l _ _ _ _) ?_
  refine wS_q809l 0x3d20 (.ldp .W64 false (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x50#64))
    [.memRead (sp0 - 0x20#64) 8, .memRead (sp0 - 0x20#64 + 8#64) 8] (by decide +kernel) hX hc
    (hra _ (by decide) (by decide))
    (fun b => ex_ldpsp _ _ _ _ _ _ _ _ _ (sp0 - 0x20#64) ((E b).regs.read 22#5) ((E b).regs.read 21#5)
      rfl rfl (hal b)
      (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega) (cr b 0x20 (by omega) (by omega))
      (by rw [show sp0 - 0x20#64 + 8#64 = sp0 - BitVec.ofNat 64 0x18 by bv_omega]
          exact cr b 0x18 (by omega) (by omega)) (sv b).2.2.2.2.1
      (by rw [show sp0 - 0x20#64 + 8#64 = sp0 - 0x18#64 by bv_omega]; exact (sv b).2.2.2.2.2.1))
    (fun b => ef_ldpsp _ _ _ _ _ _ (I.dit b) (hal b) (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega)
      (cr b 0x20 (by omega) (by omega))
      (by rw [show sp0 - 0x20#64 + 8#64 = sp0 - BitVec.ofNat 64 0x18 by bv_omega]
          exact cr b 0x18 (by omega) (by omega))) (clean_read2_q809l _ _ _ _) ?_
  refine wS_q809l 0x3d24 (.ldp .W64 false (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x40#64))
    [.memRead (sp0 - 0x30#64) 8, .memRead (sp0 - 0x30#64 + 8#64) 8] (by decide +kernel) hX hc
    (hra _ (by decide) (by decide))
    (fun b => ex_ldpsp _ _ _ _ _ _ _ _ _ (sp0 - 0x30#64) ((E b).regs.read 24#5) ((E b).regs.read 23#5)
      rfl rfl (hal b)
      (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega) (cr b 0x30 (by omega) (by omega))
      (by rw [show sp0 - 0x30#64 + 8#64 = sp0 - BitVec.ofNat 64 0x28 by bv_omega]
          exact cr b 0x28 (by omega) (by omega)) (sv b).2.2.1
      (by rw [show sp0 - 0x30#64 + 8#64 = sp0 - 0x28#64 by bv_omega]; exact (sv b).2.2.2.1))
    (fun b => ef_ldpsp _ _ _ _ _ _ (I.dit b) (hal b) (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega)
      (cr b 0x30 (by omega) (by omega))
      (by rw [show sp0 - 0x30#64 + 8#64 = sp0 - BitVec.ofNat 64 0x28 by bv_omega]
          exact cr b 0x28 (by omega) (by omega))) (clean_read2_q809l _ _ _ _) ?_
  refine wS_q809l 0x3d28 (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x30#64))
    [.memRead (sp0 - 0x40#64) 8, .memRead (sp0 - 0x40#64 + 8#64) 8] (by decide +kernel) hX hc
    (hra _ (by decide) (by decide))
    (fun b => ex_ldpsp _ _ _ _ _ _ _ _ _ (sp0 - 0x40#64) ((E b).regs.read 29#5) ((E b).regs.read 30#5)
      rfl rfl (hal b)
      (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega) (cr b 0x40 (by omega) (by omega))
      (by rw [show sp0 - 0x40#64 + 8#64 = sp0 - BitVec.ofNat 64 0x38 by bv_omega]
          exact cr b 0x38 (by omega) (by omega)) (sv b).1
      (by rw [show sp0 - 0x40#64 + 8#64 = sp0 - 0x38#64 by bv_omega]; exact (sv b).2.1))
    (fun b => ef_ldpsp _ _ _ _ _ _ (I.dit b) (hal b) (by show (X b).sp + _ = _; rw [I.sp b]; bv_omega)
      (cr b 0x40 (by omega) (by omega))
      (by rw [show sp0 - 0x40#64 + 8#64 = sp0 - BitVec.ofNat 64 0x38 by bv_omega]
          exact cr b 0x38 (by omega) (by omega))) (clean_read2_q809l _ _ _ _) ?_
  refine wAddSp 0x3d2c (by decide +kernel) hX hc (hra _ (by decide) (by decide))
    (fun b => by rw [I.sp b, hE.sp b, BitVec.sub_add_cancel]; all_goals exact Nat.le_refl _) ?_
  refine wA_q809l 0x3d30 (.ret (.gpr 30#5)) (pc' := ra) (by decide +kernel) hX hc
    (hra _ (by decide) (by decide))
    (fun b => by simp only [tw]; rw [x_ret rfl, rd_eq, show (E b).regs.read 30#5 = ra from hE.hra b]) ?_
  have hR4a : ∀ b (i : BitVec 5), (19 ≤ i.toNat ∧ i.toNat ≤ 24 ∨ i.toNat = 29 ∨ i.toNat = 30) →
      (((((((((X b).regs.write 20#5 ((E b).regs.read 20#5)).write 19#5 ((E b).regs.read 19#5)).write
        22#5 ((E b).regs.read 22#5)).write 21#5 ((E b).regs.read 21#5)).write 24#5
        ((E b).regs.read 24#5)).write 23#5 ((E b).regs.read 23#5)).write 29#5
        ((E b).regs.read 29#5)).write 30#5 ra).read i = (E b).regs.read i := by
    intro b i h
    simp only [read_write_q809l]
    repeat' split
    all_goals first | (subst_vars; first | rfl | exact (hE.hra b).symm) | (exfalso; bv_omega)
  have hR4b : ∀ b (i : BitVec 5), ¬ (19 ≤ i.toNat ∧ i.toNat ≤ 24 ∨ i.toNat = 29 ∨ i.toNat = 30) →
      (((((((((X b).regs.write 20#5 ((E b).regs.read 20#5)).write 19#5 ((E b).regs.read 19#5)).write
        22#5 ((E b).regs.read 22#5)).write 21#5 ((E b).regs.read 21#5)).write 24#5
        ((E b).regs.read 24#5)).write 23#5 ((E b).regs.read 23#5)).write 29#5
        ((E b).regs.read 29#5)).write 30#5 ra).read i = (X b).regs.read i := by
    intro b i h
    simp only [read_write_q809l]
    repeat' split
    all_goals first | rfl | (exfalso; bv_omega)
  have foot : ∀ b a, Foot p sp0 a → PlainOut (chShape p) a ∨ stackBelow p.stackLo (E b).sp a := by
    intro b a h
    rcases h with h | h
    · exact Or.inl ⟨_, List.mem_singleton_self _, h⟩
    · exact Or.inr (by rw [hE.sp b]; exact h)
  obtain ⟨lr, lvl, lvh, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ := I.low
  have r30 : ∀ b, (E b).regs.read 30 = ra := hE.hra
  refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, (r30 b).symm,
    by show (X b).sp + 0x70#64 = _; rw [I.sp b, hE.sp b, BitVec.sub_add_cancel]⟩)
    ⟨fun b => I.img hE b, ?_, fun b => ⟨(I.dit b).trans (hE.dit b).symm, ?_, fun hd _ => I.outp b hd⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => lvl i hi, fun i hi => (hi trivial).elim,
      fun h => (h trivial).elim, lperm, lvm, fun a ha => lmem a (fun h => ha ?_),
      by show (X false).sp + 0x70#64 = (X true).sp + 0x70#64; rw [lsp], rfl, ltp, lfpsr, ldit, lexcl,
      lst, los⟩
    · have hn18 : ¬ i.toNat ≤ 18 := fun h => hi (Or.inr ⟨h, id⟩)
      have hns : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      by_cases hs : (19 ≤ i.toNat ∧ i.toNat ≤ 24 ∨ i.toNat = 29 ∨ i.toNat = 30)
      · exact (hR4a false i hs).trans ((hE.low.1 i hns).trans (hR4a true i hs).symm)
      · refine (hR4b false i hs).trans ((lr i (fun h => ?_)).trans (hR4b true i hs).symm)
        simp only [Sloop] at h
        rcases h with h | h | h | h
        all_goals first | omega | exact hns h
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (foot false a (Or.inl h))
      · exact Or.inr (foot false a (Or.inr h))
  · refine ⟨⟨I.run b, (r30 b).symm,
      by show (X b).sp + 0x70#64 = _; rw [I.sp b, hE.sp b, BitVec.sub_add_cancel],
      fun i h1 h2 => ?_, fun i h1 h2 => I.vlo b i h1 h2⟩,
      fun a ha => ⟨(I.wr b).perm a, (I.wr b).vm a, (I.wr b).rd a (fun h => ha (foot b a h))⟩,
      fun a _ => ⟨(I.wr b).perm a, (I.wr b).vm a⟩, I.os b, I.tp b, (I.dit b).trans (hE.dit b).symm⟩
    by_cases hs : (19 ≤ i.toNat ∧ i.toNat ≤ 24 ∨ i.toNat = 29 ∨ i.toNat = 30)
    · exact hR4a b i hs
    · exact (hR4b b i hs).trans (I.hi b i (by omega) (by omega))

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapLoop
/-!
# q783: the loop of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem csel_val (rem : Nat) (hr : rem < 2 ^ 64) :
    (if decide ((BitVec.ofNat 64 rem).toNat < (0x4000000000#64 : BitVec 64).toNat) = true then
      BitVec.ofNat 64 rem else 0x4000000000#64) = BitVec.ofNat 64 (min rem 0x4000000000) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  by_cases h : rem < 0x4000000000
  · rw [if_pos (by simpa using h), Nat.min_eq_left (by omega)]
  · rw [if_neg (by simpa using h), Nat.min_eq_right (by omega)]

theorem ne_nohw2 : (0x1004cdc#64 : BitVec 64) ≠ ctr32NohwAddr := by decide +kernel

theorem epc : (0x1004d18#64 : BitVec 64) + 0xffffffffffffffc4#64 = 0x1004cdc#64 := by decide

theorem ne_neon2 : (0x1004d18#64 : BitVec 64) ≠ ctr32NeonAddr := by decide +kernel

theorem site_nohw2 : (0x1004cdc#64 : BitVec 64) ∈ returnSites ctr32NohwAddr := by decide +kernel
theorem site_neon2 : (0x1004d18#64 : BitVec 64) ∈ returnSites ctr32NeonAddr := by decide +kernel
theorem site_nohw1 : (0x1004cb4#64 : BitVec 64) ∈ returnSites ctr32NohwAddr := by decide +kernel
theorem site_neon1 : (0x1004cbc#64 : BitVec 64) ∈ returnSites ctr32NeonAddr := by decide +kernel

theorem append_toNat2 {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem read32_toNat2 (m : Memory) (a : BitVec 64) :
    (m.read32 a).toNat = (m.read8 (a + BitVec.ofNat 64 0)).toNat +
      256 * (m.read8 (a + BitVec.ofNat 64 1)).toNat + 65536 * (m.read8 (a + BitVec.ofNat 64 2)).toNat +
      16777216 * (m.read8 (a + BitVec.ofNat 64 3)).toNat := by
  unfold Mem.read32
  simp only [append_toNat2]
  omega

theorem readLe_w32 (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    readLe (m.write32 a v) a 4 = v.toNat := by
  have h := read32_toNat2 (m.write32 a v) a
  rw [read32_write32_same_q809l] at h
  rw [h]
  simp only [readLe]
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have e1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have e2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have e3 : a + 1#64 + 1#64 + 1#64 = a + BitVec.ofNat 64 3 := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [e0, e3, e2, e1]
  omega

theorem cw_inset (F : Facts p sp0 E) : InSet (CW sp0) (sp0 - 0x50#64) 4 := by
  intro i hi
  have := F.lo
  have e := toNat_sub_add_q809l sp0 0x50 i (by omega) (by omega)
  have e50 : (sp0 - 0x50#64).toNat = sp0.toNat - 0x50 := toNat_sub' sp0 0x50 (by omega)
  show (sp0 - 0x50#64).toNat ≤ _ ∧ _ < (sp0 - 0x50#64).toNat + 4
  rw [e, e50]; omega

theorem cw_rw {ra keyp : BitVec 64} {off : Nat} {X : Bool → State} (hE : Ctx p sp0 E ra)
    (I : Inv p sp0 E X keyp off) (b : Bool) : RwN (X b).mem (sp0 - 0x50#64) 4 := by
  have F := hE.facts_q809l
  intro i hi
  have := F.lo
  have e := toNat_sub_add_q809l sp0 0x50 i (by omega) (by omega)
  exact (I.wr b).isRw (F.stk b _ (frame_stack_q809l F (by rw [e]; omega) (by rw [e]; omega)).1).1

theorem ofNat_sub64 (a c : Nat) (hc : c ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 c = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : a - c < 2 ^ 64)]
  omega

/-- After a loop chunk's call, at `0x1004cdc`. -/
theorem post_loop {ra keyp : BitVec 64} {off c : Nat} {Y : Bool → State}
    (hE : Ctx p sp0 E ra) (I : Inv p sp0 E Y keyp (off + c))
    (hpc : ∀ b, (Y b).pc = 0x1004cdc#64)
    (x19 : ∀ b, (Y b).regs.read 19#5 = keyp)
    (x20 : ∀ b, (Y b).regs.read 20#5 = p.arg.out + BitVec.ofNat 64 off)
    (x21 : ∀ b, (Y b).regs.read 21#5 = p.arg.inp + BitVec.ofNat 64 off)
    (x22 : ∀ b, (Y b).regs.read 22#5 = BitVec.ofNat 64 c)
    (x23 : ∀ b, (Y b).regs.read 23#5 = 0x4000000000#64)
    (x24 : ∀ b, (Y b).regs.read 24#5 = BitVec.ofNat 64 (p.arg.n - off))
    (hcd : c = min (p.arg.n - off) 0x4000000000) (hal : off % 64 = 0)
    (hcnt : p.arg.ctr + BitVec.ofNat 32 (off / 64) = 0#32) (hlt : off < p.arg.n)
    (hnext : ∀ X', Head p sp0 E X' keyp (off + 0x4000000000) → Reach2 k E X' (Qfin p E))
    (hexit : ∀ X', AtExit p sp0 E X' keyp → Reach2 k E X' (Qfin p E)) :
    Reach2 k E Y (Qfin p E) := by
  have F := hE.facts_q809l
  have hn := F.hn
  have hlo := F.lo
  have hX : ∀ b, (Y b).status = .Running ∧ (Y b).dit = true := fun b => ⟨I.run b, I.dit b⟩
  have hc : ∀ b, Code (Y b).mem := fun b => code_of_loaded_q809l (I.img hE b)
  have hsp : ∀ b, (Y b).sp.toNat < (E b).sp.toNat := by
    intro b; rw [I.sp b, hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega
  have x29 : ∀ b, (Y b).regs.read 29#5 = sp0 - 0x40#64 := fun b => I.r29 b
  have hea : ∀ b, (Y b).regs.read 29#5 + 0xfffffffffffffff0#64 = sp0 - 0x50#64 := fun b => by
    rw [x29 b]; bv_omega
  -- the registers and memory after `0x1004cec`
  let R3 : Bool → RegFile := fun b => ((((Y b).regs.write 24#5 ((Y b).regs.read 24#5 - (Y b).regs.read 22#5)).write
    21#5 ((Y b).regs.read 21#5 + (Y b).regs.read 22#5)).write 20#5
      ((Y b).regs.read 20#5 + (Y b).regs.read 22#5))
  let M3 : Bool → Memory := fun b => (Y b).mem.write32 (sp0 - 0x50#64) 0#32
  let P3 : Bool → PState := fun b => cmp64 ((Y b).regs.read 24#5) ((Y b).regs.read 22#5)
  have hR3 : ∀ b, HiKeep (Y b).regs (R3 b) := fun b =>
    (((HiKeep.refl _).w 24#5 _ (by decide)).w 21#5 _ (by decide)).w 20#5 _ (by decide)
  have h19 : ∀ b, (R3 b).read 19 = keyp := fun b => by
    simp (disch := decide) only [R3, rd_ne_q809l]; exact x19 b
  have h29 : ∀ b, (R3 b).read 29 = sp0 - 0x40#64 := fun b => by
    simp (disch := decide) only [R3, rd_ne_q809l]; exact x29 b
  have hM3 : ∀ b, Wrote (CW sp0) (Y b).mem (M3 b) := fun b =>
    Wrote.w32_q809l _ (cw_inset F) (cw_rw hE I b)
  have hcw : ∀ b, readLe (M3 b) (sp0 - 0x50#64) 4 = 0 := fun b => readLe_w32 _ _ _
  have hc3 : ∀ b, Code (M3 b) := fun b =>
    code_of_loaded_q809l ((I.tw hE R3 M3 0#64 P3 hR3 h19 h29 hM3).img hE b)
  have r24 : ∀ b, (R3 b).read 24#5 = BitVec.ofNat 64 (p.arg.n - off) - BitVec.ofNat 64 c := by
    intro b; simp (disch := decide) only [R3, rd_ne_q809l, rd_eq]; rw [x24 b, x22 b]
  have r21 : ∀ b, (R3 b).read 21#5 = p.arg.inp + BitVec.ofNat 64 (off + c) := by
    intro b; simp (disch := decide) only [R3, rd_ne_q809l, rd_eq]
    rw [x21 b, x22 b, BitVec.add_assoc, BitVec.ofNat_add]
  have r20 : ∀ b, (R3 b).read 20#5 = p.arg.out + BitVec.ofNat 64 (off + c) := by
    intro b; simp (disch := decide) only [R3, rd_ne_q809l, rd_eq]
    rw [x20 b, x22 b, BitVec.add_assoc, BitVec.ofNat_add]
  have r23 : ∀ b, (R3 b).read 23#5 = 0x4000000000#64 := by
    intro b; simp (disch := decide) only [R3, rd_ne_q809l, rd_eq]; exact x23 b
  rw [tw_self hpc]
  -- the common straight-line part, up to the branch at `0x1004cec`
  have common : ∀ (t : BitVec 64) (Q' : (Bool → State) → Prop),
      (∀ b, (if ConditionHolds .EQ (P3 b) then 0x1004cec#64 + 0x30#64 else 0x1004cec#64 + 4#64) = t) →
      (t ≠ 0x1004cdc#64 ∧ t ≠ 0x1004ce0#64 ∧ t ≠ 0x1004ce4#64 ∧ t ≠ 0x1004ce8#64 ∧ t ≠ 0x1004cec#64) →
      Reach k (fk (tw Y (fun b => (Y b).regs) (fun b => (Y b).mem) 0x1004cdc#64
        (fun b => (Y b).pstate)) t) (tw Y R3 M3 t P3) Q' →
      Reach k (fk (tw Y (fun b => (Y b).regs) (fun b => (Y b).mem) 0x1004cdc#64
        (fun b => (Y b).pstate)) t) (tw Y (fun b => (Y b).regs) (fun b => (Y b).mem) 0x1004cdc#64
        (fun b => (Y b).pstate)) Q' := by
    intro t Q' ht hne h
    refine wA_q809l 0x3cdc (.addSubShift .W64 .SUBS (.gpr 24#5) (.gpr 24#5) (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; exact hne.1.symm)
      (fun b => x_subsReg rfl rfl rfl) ?_
    refine wA_q809l 0x3ce0 (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; exact hne.2.1.symm)
      (fun b => x_addReg rfl rfl rfl) ?_
    refine wA_q809l 0x3ce4 (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 20#5) (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; exact hne.2.2.1.symm)
      (fun b => x_addReg rfl rfl rfl) ?_
    refine wS_q809l 0x3ce8 (.str .W32 .xzr (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64))
      [.memWrite (sp0 - 0x50#64) 4] (by decide +kernel) hX hc
      (fun b => by rw [fk_ra_q809l]; exact hne.2.2.2.1.symm)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ _ 0#64 (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l]; rw [hea b]; rfl)
        (canWrite_rw_q809l (cw_rw hE I b)) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (I.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l]; rw [hea b]; rfl)
        (canWrite_rw_q809l (cw_rw hE I b))) (clean_write_q809l _ _) ?_
    refine wA_q809l 0x3cec (.bCond .EQ 0x30#64) (by decide +kernel) hX hc3
      (fun b => by rw [fk_ra_q809l]; exact hne.2.2.2.2.symm) (fun b => x_bcond_q809l .EQ _ t (ht b)) h
  by_cases hfin : p.arg.n - off = c
  · have hoc : off + c = p.arg.n := by omega
    rw [hoc] at I
    refine Reach2.seg_q809l 0x1004d1c#64 hsp (common _ _ (fun b => ?_) (by decide) ?_)
    · simp only [P3]; rw [cond_eq, x24 b, x22 b, hfin, if_pos (by simp)]; rfl
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    exact hexit _ ⟨I.tw hE R3 M3 _ P3 hR3 h19 h29 hM3, fun b => rfl⟩
  · have hc4 : c = 0x4000000000 := by omega
    refine Reach2.seg_q809l 0x1004cf0#64 hsp (common _ _ (fun b => ?_) (by decide) ?_)
    · simp only [P3]; rw [cond_eq, x24 b, x22 b, if_neg]; rfl
      intro h
      have h' := congrArg BitVec.toNat (of_decide_eq_true h)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h'
      exact hfin h'
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    subst hc4
    refine hnext _ ⟨I.tw hE R3 M3 _ P3 hR3 h19 h29 hM3, fun b => rfl, r20, r21, r23,
      fun b => ?_, hcw, ?_, by omega, by omega⟩
    · show (R3 b).read 24#5 = _
      rw [r24 b, ofNat_sub64 _ _ (by omega) (by omega),
        show p.arg.n - off - 0x4000000000 = p.arg.n - (off + 0x4000000000) by omega]
    · rw [show (off + 0x4000000000) / 64 = off / 64 + 2 ^ 32 by omega, BitVec.ofNat_add]
      rw [show (BitVec.ofNat 32 (2 ^ 32) : BitVec 32) = 0#32 by decide, BitVec.add_zero]
      exact hcnt

/-- One iteration of the loop from its head. -/
theorem loop_step {ra keyp : BitVec 64} {off : Nat} {X : Bool → State}
    (hN : CalleeOk k ctr32NohwAddr (fun n => 0 < n))
    (hV : CalleeOk k ctr32NeonAddr (fun n => 192 ≤ n)) (hE : Ctx p sp0 E ra)
    (H : Head p sp0 E X keyp off)
    (hnext : ∀ X', Head p sp0 E X' keyp (off + 0x4000000000) → Reach2 k E X' (Qfin p E))
    (hexit : ∀ X', AtExit p sp0 E X' keyp → Reach2 k E X' (Qfin p E)) :
    Reach2 k E X (Qfin p E) := by
  have F := hE.facts_q809l
  have I := H.inv
  have hn := F.hn
  have hlo := F.lo
  have hlt := H.lt
  obtain ⟨rem, hrem⟩ : ∃ rem, rem = p.arg.n - off := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = min rem 0x4000000000 := ⟨_, rfl⟩
  have hX : ∀ b, (X b).status = .Running ∧ (X b).dit = true := fun b => ⟨I.run b, I.dit b⟩
  have hc : ∀ b, Code (X b).mem := fun b => code_of_loaded_q809l (I.img hE b)
  have hsp : ∀ b, (X b).sp.toNat < (E b).sp.toNat := by
    intro b; rw [I.sp b, hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega
  have x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 rem := fun b => by rw [hrem]; exact H.x24 b
  have x23 : ∀ b, (X b).regs.read 23#5 = 0x4000000000#64 := fun b => H.x23 b
  have x20 : ∀ b, (X b).regs.read 20#5 = p.arg.out + BitVec.ofNat 64 off := fun b => H.x20 b
  have x21 : ∀ b, (X b).regs.read 21#5 = p.arg.inp + BitVec.ofNat 64 off := fun b => H.x21 b
  have x19 : ∀ b, (X b).regs.read 19#5 = keyp := fun b => I.r19 b
  have x29 : ∀ b, (X b).regs.read 29#5 = sp0 - 0x40#64 := fun b => I.r29 b
  rw [tw_self H.pc]
  by_cases hsm : rem < 192
  · refine Reach2.seg_q809l 0x1008fe0#64 hsp ?_
    refine wA_q809l 0x3cf0 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpReg rfl rfl) ?_
    refine wA_q809l 0x3cf4 (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 29#5) 0x010#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_subImm rfl rfl _) ?_
    refine wA_q809l 0x3cf8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3cfc (.condSelect .W64 .CSEL (.gpr 22#5) (.gpr 24#5) (.gpr 23#5) .CC)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_csel64 rfl rfl rfl .CC (BitVec.ofNat 64 c) ?_) ?_
    · rw [cond_cc]
      simp (disch := decide) only [rd_ne_q809l]
      rw [x24 b, x23 b, hcd]
      exact csel_val rem (by omega)
    refine wA_q809l 0x3d00 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3d04 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 19#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3d08 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3d0c (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 0x0c0#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpImm rfl _) ?_
    refine wA_q809l 0x3d10 (.bCond .CC 0xffffffffffffffc8#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_bcond_q809l .CC _ 0x1004cd8#64 ?_) ?_
    · rw [cond_cc]
      simp (disch := decide) only [rd_ne_q809l]
      rw [x24 b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos (by simp; omega)]; decide
    refine wA_q809l 0x3cd8 (.bl 0x4308#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_bl _) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    have hc0 : 0 < c := by omega
    refine Reach2.chunk hN hE (off := off) (c := c) (cw := 0#32) (rs := 0x1004cdc#64)
      (I.tw hE _ _ _ _ (fun b => ((((((((HiKeep.refl _).w 4#5 _ (by decide)).w 0#5 _ (by decide)).w 22#5 _
          (by decide)).w 1#5 _ (by decide)).w 3#5 _ (by decide)).w 2#5 _ (by decide)).w 30#5 _ (by decide)))
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x19 b)
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x29 b)
        (fun b => Wrote.refl_q809l _ _))
      (fun b => rfl) (fun b => (rd_eq _ _ _).trans (by decide)) site_nohw2 ne_nohw2
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x20 b)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x21 b)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; rfl)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x19 b)
      (fun b => by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [x29 b]; bv_omega)
      hc0 hc0 (by omega) (by simp; omega) (fun b => H.cw b) H.cnt H.al
      (fun R IR hpcR hregs => post_loop hE IR hpcR
        (fun b => (hregs b 19#5 (by decide) (by decide)).trans
          (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x19 b))
        (fun b => (hregs b 20#5 (by decide) (by decide)).trans
          (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x20 b))
        (fun b => (hregs b 21#5 (by decide) (by decide)).trans
          (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x21 b))
        (fun b => (hregs b 22#5 (by decide) (by decide)).trans
          (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']))
        (fun b => (hregs b 23#5 (by decide) (by decide)).trans
          (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x23 b))
        (fun b => (hregs b 24#5 (by decide) (by decide)).trans
          (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [x24 b, hrem]))
        (by rw [hcd, hrem]) H.al H.cnt H.lt hnext hexit)
  · refine Reach2.seg_q809l 0x1009360#64 hsp ?_
    refine wA_q809l 0x3cf0 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpReg rfl rfl) ?_
    refine wA_q809l 0x3cf4 (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 29#5) 0x010#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_subImm rfl rfl _) ?_
    refine wA_q809l 0x3cf8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3cfc (.condSelect .W64 .CSEL (.gpr 22#5) (.gpr 24#5) (.gpr 23#5) .CC)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_csel64 rfl rfl rfl .CC (BitVec.ofNat 64 c) ?_) ?_
    · rw [cond_cc]
      simp (disch := decide) only [rd_ne_q809l]
      rw [x24 b, x23 b, hcd]
      exact csel_val rem (by omega)
    refine wA_q809l 0x3d00 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3d04 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 19#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3d08 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3d0c (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 0x0c0#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpImm rfl _) ?_
    refine wA_q809l 0x3d10 (.bCond .CC 0xffffffffffffffc8#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_bcond_q809l .CC _ 0x1004d14#64 ?_) ?_
    · rw [cond_cc]
      simp (disch := decide) only [rd_ne_q809l]
      rw [x24 b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg (by simp; omega)]; decide
    refine wA_q809l 0x3d14 (.bl 0x464c#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_bl _) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    have hc0 : 0 < c := by omega
    refine Reach2.chunk hV hE (off := off) (c := c) (cw := 0#32) (rs := 0x1004d18#64)
      (I.tw hE _ _ _ _ (fun b => ((((((((HiKeep.refl _).w 4#5 _ (by decide)).w 0#5 _ (by decide)).w 22#5 _
          (by decide)).w 1#5 _ (by decide)).w 3#5 _ (by decide)).w 2#5 _ (by decide)).w 30#5 _ (by decide)))
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x19 b)
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x29 b)
        (fun b => Wrote.refl_q809l _ _))
      (fun b => rfl) (fun b => (rd_eq _ _ _).trans (by decide)) site_neon2 ne_neon2
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x20 b)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x21 b)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; rfl)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x19 b)
      (fun b => by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [x29 b]; bv_omega)
      (by show 192 ≤ c; omega) hc0 (by omega) (by simp; omega) (fun b => H.cw b) H.cnt H.al
      (fun R IR hpcR hregs => by
        have hspR : ∀ b, (R b).sp.toNat < (E b).sp.toNat := by
          intro b; rw [IR.sp b, hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega
        have hXR : ∀ b, (R b).status = .Running ∧ (R b).dit = true := fun b => ⟨IR.run b, IR.dit b⟩
        have hcR : ∀ b, Code (R b).mem := fun b => code_of_loaded_q809l (IR.img hE b)
        rw [tw_self hpcR]
        refine Reach2.seg_q809l 0x1004cdc#64 hspR ?_
        refine wA_q809l 0x3d18 (.b 0xffffffffffffffc4#64) (pc' := 0x1004cdc#64) (by decide +kernel) hXR hcR
          (fun b => by rw [fk_ra_q809l]; decide) (fun b => by simp only [tw]; rw [x_b, epc]) ?_
        refine Reach.done_q809l (fun b => Or.inl ⟨IR.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
        exact post_loop hE (IR.tw hE _ _ _ _ (fun b => HiKeep.refl _) (fun b => IR.r19 b)
          (fun b => IR.r29 b) (fun b => Wrote.refl_q809l _ _)) (fun b => rfl)
          (fun b => (hregs b 19#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x19 b))
          (fun b => (hregs b 20#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x20 b))
          (fun b => (hregs b 21#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x21 b))
          (fun b => (hregs b 22#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']))
          (fun b => (hregs b 23#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x23 b))
          (fun b => (hregs b 24#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [x24 b, hrem]))
          (by rw [hcd, hrem]) H.al H.cnt H.lt hnext hexit)

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapFirst
/-!
# q783: the first chunk of `CRYPTO_chacha_20` (counter not yet zero)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

section
variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d m : BitVec 5}

theorem x_mov32 (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (((R.read m).truncate 32).zeroExtend 64)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execLogicalShift, rr32z, rr32 hm, evalLogical, Bool.false_eq_true,
    if_false, BitVec.zero_or]
  rw [wr32 hd, adv]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [shiftVal, shift32]

end

/-- After the first chunk's call, at `0x1004cbc`. -/
theorem post_first {ra keyp : BitVec 64} {c : Nat} {Y : Bool → State}
    (hE : Ctx p sp0 E ra) (I : Inv p sp0 E Y keyp (0 + c))
    (hpc : ∀ b, (Y b).pc = 0x1004cbc#64)
    (x19 : ∀ b, (Y b).regs.read 19#5 = keyp)
    (x20 : ∀ b, (Y b).regs.read 20#5 = p.arg.out)
    (x21 : ∀ b, (Y b).regs.read 21#5 = p.arg.inp)
    (x22 : ∀ b, (Y b).regs.read 22#5 = BitVec.ofNat 64 p.arg.n)
    (x23 : ∀ b, (Y b).regs.read 23#5 = BitVec.ofNat 64 c)
    (hcd : c = min p.arg.n (0x4000000000 - 64 * p.arg.ctr.toNat))
    (hnext : ∀ X', Head p sp0 E X' keyp c → Reach2 k E X' (Qfin p E))
    (hexit : ∀ X', AtExit p sp0 E X' keyp → Reach2 k E X' (Qfin p E)) :
    Reach2 k E Y (Qfin p E) := by
  have F := hE.facts_q809l
  have hn := F.hn
  have hlo := F.lo
  have hct := p.arg.ctr.isLt
  rw [Nat.zero_add] at I
  have hX : ∀ b, (Y b).status = .Running ∧ (Y b).dit = true := fun b => ⟨I.run b, I.dit b⟩
  have hc : ∀ b, Code (Y b).mem := fun b => code_of_loaded_q809l (I.img hE b)
  have hsp : ∀ b, (Y b).sp.toNat < (E b).sp.toNat := by
    intro b; rw [I.sp b, hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega
  have x29 : ∀ b, (Y b).regs.read 29#5 = sp0 - 0x40#64 := fun b => I.r29 b
  have hea : ∀ b, (Y b).regs.read 29#5 + 0xfffffffffffffff0#64 = sp0 - 0x50#64 := fun b => by
    rw [x29 b]; bv_omega
  let R2 : Bool → RegFile := fun b =>
    (Y b).regs.write 24#5 ((Y b).regs.read 22#5 - (Y b).regs.read 23#5)
  let M3 : Bool → Memory := fun b => (Y b).mem.write32 (sp0 - 0x50#64) 0#32
  let P3 : Bool → PState := fun b => cmp64 ((Y b).regs.read 22#5) ((Y b).regs.read 23#5)
  have hM3 : ∀ b, Wrote (CW sp0) (Y b).mem (M3 b) := fun b =>
    Wrote.w32_q809l _ (cw_inset F) (cw_rw hE I b)
  have hcw : ∀ b, readLe (M3 b) (sp0 - 0x50#64) 4 = 0 := fun b => readLe_w32 _ _ _
  have hR2 : ∀ b, HiKeep (Y b).regs (R2 b) := fun b => (HiKeep.refl _).w 24#5 _ (by decide)
  have h19 : ∀ b, (R2 b).read 19 = keyp := fun b => by
    simp (disch := decide) only [R2, rd_ne_q809l]; exact x19 b
  have h29 : ∀ b, (R2 b).read 29 = sp0 - 0x40#64 := fun b => by
    simp (disch := decide) only [R2, rd_ne_q809l]; exact x29 b
  have hc3 : ∀ b, Code (M3 b) := fun b =>
    code_of_loaded_q809l ((I.tw hE R2 M3 0#64 P3 hR2 h19 h29 hM3).img hE b)
  have common : ∀ (tpc t : BitVec 64) (Q' : (Bool → State) → Prop),
      (∀ b, (if ConditionHolds .EQ (P3 b) then 0x1004cc4#64 + 0x58#64 else 0x1004cc4#64 + 4#64) = t) →
      (tpc ≠ 0x1004cbc#64 ∧ tpc ≠ 0x1004cc0#64 ∧ tpc ≠ 0x1004cc4#64) →
      Reach k (fk (tw Y (fun b => (Y b).regs) (fun b => (Y b).mem) 0x1004cbc#64
        (fun b => (Y b).pstate)) tpc) (tw Y R2 M3 t P3) Q' →
      Reach k (fk (tw Y (fun b => (Y b).regs) (fun b => (Y b).mem) 0x1004cbc#64
        (fun b => (Y b).pstate)) tpc) (tw Y (fun b => (Y b).regs) (fun b => (Y b).mem) 0x1004cbc#64
        (fun b => (Y b).pstate)) Q' := by
    intro tpc t Q' ht hne h
    refine wA_q809l 0x3cbc (.addSubShift .W64 .SUBS (.gpr 24#5) (.gpr 22#5) (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; exact hne.1.symm)
      (fun b => x_subsReg rfl rfl rfl) ?_
    refine wS_q809l 0x3cc0 (.str .W32 .xzr (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff0#64))
      [.memWrite (sp0 - 0x50#64) 4] (by decide +kernel) hX hc
      (fun b => by rw [fk_ra_q809l]; exact hne.2.1.symm)
      (fun b => ex_str_q809l _ _ _ _ _ _ _ _ _ _ 0#64 (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [rd_ne_q809l]; rw [hea b]; rfl)
        (canWrite_rw_q809l (cw_rw hE I b)) rfl)
      (fun b => ef_str_q809l _ _ _ _ _ _ (I.dit b) (al_gpr_q809l _ _ ⟨_, rfl⟩)
        (by rw [am_un_q809l _ _ rfl]; simp (disch := decide) only [tw, st, rd_ne_q809l]; rw [hea b]; rfl)
        (canWrite_rw_q809l (cw_rw hE I b))) (clean_write_q809l _ _) ?_
    exact wA_q809l 0x3cc4 (.bCond .EQ 0x58#64) (by decide +kernel) hX hc3
      (fun b => by rw [fk_ra_q809l]; exact hne.2.2.symm) (fun b => x_bcond_q809l .EQ _ t (ht b)) h
  have hcn : c ≤ p.arg.n := by omega
  rw [tw_self hpc]
  by_cases hfin : p.arg.n = c
  · rw [← hfin] at I
    refine Reach2.seg_q809l 0x1004d1c#64 hsp (common _ 0x1004d1c#64 _ (fun b => ?_) (by decide) ?_)
    · simp only [P3]; rw [cond_eq, x22 b, x23 b, hfin, if_pos (by simp)]; rfl
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    exact hexit _ ⟨I.tw hE R2 M3 _ P3 hR2 h19 h29 hM3, fun b => rfl⟩
  · have hc4 : c = 0x4000000000 - 64 * p.arg.ctr.toNat := by omega
    refine Reach2.seg_q809l 0x1004cf0#64 hsp (common _ 0x1004cc8#64 _ (fun b => ?_) (by decide) ?_)
    · simp only [P3]; rw [cond_eq, x22 b, x23 b, if_neg]
      · decide
      intro h
      have h' := congrArg BitVec.toNat (of_decide_eq_true h)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h'
      exact hfin h'
    refine wA_q809l 0x3cc8 (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc3 (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_addReg rfl rfl rfl) ?_
    refine wA_q809l 0x3ccc (.addSubShift .W64 .ADD (.gpr 20#5) (.gpr 20#5) (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc3 (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_addReg rfl rfl rfl) ?_
    refine wA_q809l 0x3cd0 (.moveWide .W64 .MOVZ (.gpr 23#5) 0x0040#16 32)
      (by decide +kernel) hX hc3 (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_movz32 rfl) ?_
    refine wA_q809l 0x3cd4 (.b 0x1c#64) (pc' := 0x1004cf0#64) (by decide +kernel) hX hc3
      (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => by
        simp only [tw]
        rw [x_b, show (0x1004cc8#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 0x1c#64 = 0x1004cf0#64 by decide])
      ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    refine hnext _ ⟨I.tw hE _ M3 _ P3 (fun b => (((hR2 b).w 21#5 _ (by decide)).w 20#5 _
      (by decide)).w 23#5 _ (by decide))
      (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact h19 b)
      (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact h29 b) hM3, fun b => rfl,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, hcw, ?_, by omega, by omega⟩
    · simp (disch := decide) only [tw, st, R2, rd_ne_q809l, rd_eq']
      rw [x20 b, x23 b]
    · simp (disch := decide) only [tw, st, R2, rd_ne_q809l, rd_eq']
      rw [x21 b, x23 b]
    · simp (disch := decide) only [tw, st, R2, rd_ne_q809l, rd_eq']
    · simp (disch := decide) only [tw, st, R2, rd_ne_q809l, rd_eq']
      rw [x22 b, x23 b, ofNat_sub64 _ _ hcn hn]
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show c / 64 = 2 ^ 32 - p.arg.ctr.toNat by omega]
      simp
      omega

theorem lval (r : BitVec 64) (ct : BitVec 32) (h : r.setWidth 32 = ct) :
    0x4000000000#64 - ((r.truncate 32).zeroExtend 64) <<< (6 % 64) =
      BitVec.ofNat 64 (0x4000000000 - 64 * ct.toNat) := by
  rw [BitVec.truncate_eq_setWidth, h]
  have := ct.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, show (BitVec.zeroExtend 64 ct).toNat = ct.toNat from BitVec.toNat_setWidth_of_le (by omega),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 6 % 64 = 6 from rfl, Nat.mod_eq_of_lt (by omega : ct.toNat * 2 ^ 6 < 2 ^ 64)]
  omega

theorem csel_min (n L c : Nat) (hn : n < 2 ^ 64) (hL : L < 2 ^ 64) (hc : c = min n L) :
    (if decide ((BitVec.ofNat 64 L).toNat < (BitVec.ofNat 64 n).toNat) = true then
      BitVec.ofNat 64 L else BitVec.ofNat 64 n) = BitVec.ofNat 64 c := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hL]
  by_cases h : L < n
  · rw [if_pos (by simpa using h), hc, Nat.min_eq_right (by omega)]
  · rw [if_neg (by simpa using h), hc, Nat.min_eq_left (by omega)]

theorem ne_nohw1 : (0x1004cb4#64 : BitVec 64) ≠ ctr32NohwAddr := by decide +kernel
theorem ne_neon1 : (0x1004cbc#64 : BitVec 64) ≠ ctr32NeonAddr := by decide +kernel
theorem epc1 : (0x1004cb4#64 : BitVec 64) + 0x8#64 = 0x1004cbc#64 := by decide

theorem head_ok {ra keyp : BitVec 64} (hN : CalleeOk k ctr32NohwAddr (fun n => 0 < n))
    (hV : CalleeOk k ctr32NeonAddr (fun n => 192 ≤ n)) (hE : Ctx p sp0 E ra) :
    ∀ m off (X : Bool → State), p.arg.n - off = m → Head p sp0 E X keyp off →
      Reach2 k E X (Qfin p E) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro off X hm H
    refine loop_step hN hV hE H (fun X' H' => ?_) (fun X' H' => exit_ok hE H')
    have h1 := H.lt
    have h2 := H'.lt
    exact ih _ (by omega) _ X' rfl H'

theorem c7_ok_q809l_oai {ra keyp : BitVec 64} {X : Bool → State}
    (hN : CalleeOk k ctr32NohwAddr (fun n => 0 < n))
    (hV : CalleeOk k ctr32NeonAddr (fun n => 192 ≤ n)) (hE : Ctx p sp0 E ra)
    (H : At7c p sp0 E X keyp) : Reach2 k E X (Qfin p E) := by
  have F := hE.facts_q809l
  have I := H.inv
  have hn := F.hn
  have hlo := F.lo
  have hct := p.arg.ctr.isLt
  have hX : ∀ b, (X b).status = .Running ∧ (X b).dit = true := fun b => ⟨I.run b, I.dit b⟩
  have hc : ∀ b, Code (X b).mem := fun b => code_of_loaded_q809l (I.img hE b)
  have hsp : ∀ b, (X b).sp.toNat < (E b).sp.toNat := by
    intro b; rw [I.sp b, hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega
  have x19 : ∀ b, (X b).regs.read 19#5 = keyp := fun b => I.r19 b
  have x20 : ∀ b, (X b).regs.read 20#5 = p.arg.out := fun b => H.x20 b
  have x21 : ∀ b, (X b).regs.read 21#5 = p.arg.inp := fun b => H.x21 b
  have x22 : ∀ b, (X b).regs.read 22#5 = BitVec.ofNat 64 p.arg.n := fun b => H.x22 b
  have x29 : ∀ b, (X b).regs.read 29#5 = sp0 - 0x40#64 := fun b => I.r29 b
  have x5 : ∀ b, ((X b).regs.read 5#5).setWidth 32 = p.arg.ctr := fun b => H.x5 b
  have hnext : ∀ off X', Head p sp0 E X' keyp off → Reach2 k E X' (Qfin p E) :=
    fun off X' H' => head_ok hN hV hE _ off X' rfl H'
  have hexit : ∀ X', AtExit p sp0 E X' keyp → Reach2 k E X' (Qfin p E) :=
    fun X' H' => exit_ok hE H'
  rw [tw_self H.pc]
  by_cases hn0 : p.arg.n = 0
  · rw [show (0 : Nat) = p.arg.n from hn0.symm] at I
    refine Reach2.seg_q809l 0x1004d1c#64 hsp ?_
    refine wA_q809l 0x3c7c (.cbz .W64 false (.gpr 22#5) 0xa0#64) (pc' := 0x1004d1c#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_cbz rfl _ _ (by rw [x22 b, hn0, if_pos rfl]; decide)) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    exact hexit _ ⟨I.tw hE _ _ _ _ (fun b => HiKeep.refl _) x19 x29 (fun b => Wrote.refl_q809l _ _),
      fun b => rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = min p.arg.n (0x4000000000 - 64 * p.arg.ctr.toNat) := ⟨_, rfl⟩
  have hc0 : 0 < c := by omega
  have hcz : ∀ b, (if (X b).regs.read 22#5 = 0#64 then 0x1004c7c#64 + 0xa0#64
      else 0x1004c7c#64 + 4#64) = 0x1004c80#64 := fun b => by
    rw [x22 b, if_neg]; · decide
    intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h'
    exact hn0 h'
  by_cases hsm : c < 192
  · refine Reach2.seg_q809l 0x1008fe0#64 hsp ?_
    refine wA_q809l 0x3c7c (.cbz .W64 false (.gpr 22#5) 0xa0#64) (pc' := 0x1004c80#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cbz rfl _ _ (hcz b)) ?_
    refine wA_q809l 0x3c80 (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov32 rfl rfl) ?_
    refine wA_q809l 0x3c84 (.moveWide .W64 .MOVZ (.gpr 9#5) 0x0040#16 32)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_movz32 rfl) ?_
    refine wA_q809l 0x3c88 (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 29#5) 0x010#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_subImm rfl rfl _) ?_
    refine wA_q809l 0x3c8c (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 6)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_subShift rfl rfl rfl 6) ?_
    refine wA_q809l 0x3c90 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c94 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c98 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 19#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c9c (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpReg rfl rfl) ?_
    refine wA_q809l 0x3ca0 (.condSelect .W64 .CSEL (.gpr 23#5) (.gpr 8#5) (.gpr 22#5) .CC)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_csel64 rfl rfl rfl .CC (BitVec.ofNat 64 c) ?_) ?_
    · rw [cond_cc]
      simp (disch := decide) only [rd_ne_q809l, rd_eq']
      rw [x22 b, lval _ _ (x5 b)]
      exact csel_min _ _ _ (by omega) (by omega) hcd
    refine wA_q809l 0x3ca4 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3ca8 (.addSubImm .W64 .SUBS .xzr (.gpr 23#5) 0x0c0#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpImm rfl _) ?_
    refine wA_q809l 0x3cac (.bCond .CS 0xc#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_bcond_q809l .CS _ 0x1004cb0#64 ?_) ?_
    · rw [cond_cs]
      simp (disch := decide) only [rd_ne_q809l, rd_eq']
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg (by simp; omega)]; decide
    refine wA_q809l 0x3cb0 (.bl 0x4330#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_bl _) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    refine Reach2.chunk hN hE (off := 0) (c := c) (cw := p.arg.ctr) (rs := 0x1004cb4#64)
      (I.tw hE _ _ _ _ (fun b => (((((((((((HiKeep.refl _).w 8#5 _ (by decide)).w 9#5 _ (by decide)).w
          4#5 _ (by decide)).w 8#5 _ (by decide)).w 0#5 _ (by decide)).w 1#5 _ (by decide)).w 3#5 _
          (by decide)).w 23#5 _ (by decide)).w 2#5 _ (by decide)).w 30#5 _ (by decide)))
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x19 b)
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x29 b)
        (fun b => Wrote.refl_q809l _ _))
      (fun b => rfl) (fun b => (rd_eq _ _ _).trans (by decide)) site_nohw1 ne_nohw1
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact (x20 b).trans (BitVec.add_zero _).symm)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact (x21 b).trans (BitVec.add_zero _).symm)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq, rd_eq']; rfl)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x19 b)
      (fun b => by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [x29 b]; bv_omega)
      hc0 hc0 (by omega) (by omega) (fun b => H.cw b) (by simp) rfl
      (fun R IR hpcR hregs => by
        have hspR : ∀ b, (R b).sp.toNat < (E b).sp.toNat := by
          intro b; rw [IR.sp b, hE.sp b, toNat_sub' sp0 0x70 (by omega)]; omega
        have hXR : ∀ b, (R b).status = .Running ∧ (R b).dit = true := fun b => ⟨IR.run b, IR.dit b⟩
        have hcR : ∀ b, Code (R b).mem := fun b => code_of_loaded_q809l (IR.img hE b)
        rw [tw_self hpcR]
        refine Reach2.seg_q809l 0x1004cbc#64 hspR ?_
        refine wA_q809l 0x3cb4 (.b 0x8#64) (pc' := 0x1004cbc#64) (by decide +kernel) hXR hcR
          (fun b => by rw [fk_ra_q809l]; decide) (fun b => by simp only [tw]; rw [x_b, epc1]) ?_
        refine Reach.done_q809l (fun b => Or.inl ⟨IR.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
        exact post_first hE (IR.tw hE _ _ _ _ (fun b => HiKeep.refl _) (fun b => IR.r19 b)
          (fun b => IR.r29 b) (fun b => Wrote.refl_q809l _ _)) (fun b => rfl)
          (fun b => (hregs b 19#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x19 b))
          (fun b => (hregs b 20#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x20 b))
          (fun b => (hregs b 21#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x21 b))
          (fun b => (hregs b 22#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x22 b))
          (fun b => (hregs b 23#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']))
          hcd (hnext _) hexit)
  · refine Reach2.seg_q809l 0x1009360#64 hsp ?_
    refine wA_q809l 0x3c7c (.cbz .W64 false (.gpr 22#5) 0xa0#64) (pc' := 0x1004c80#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cbz rfl _ _ (hcz b)) ?_
    refine wA_q809l 0x3c80 (.logicalShift .W32 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov32 rfl rfl) ?_
    refine wA_q809l 0x3c84 (.moveWide .W64 .MOVZ (.gpr 9#5) 0x0040#16 32)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_movz32 rfl) ?_
    refine wA_q809l 0x3c88 (.addSubImm .W64 .SUB (.gpr 4#5) (.gpr 29#5) 0x010#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_subImm rfl rfl _) ?_
    refine wA_q809l 0x3c8c (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 6)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_subShift rfl rfl rfl 6) ?_
    refine wA_q809l 0x3c90 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c94 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c98 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 19#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3c9c (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 22#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpReg rfl rfl) ?_
    refine wA_q809l 0x3ca0 (.condSelect .W64 .CSEL (.gpr 23#5) (.gpr 8#5) (.gpr 22#5) .CC)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_csel64 rfl rfl rfl .CC (BitVec.ofNat 64 c) ?_) ?_
    · rw [cond_cc]
      simp (disch := decide) only [rd_ne_q809l, rd_eq']
      rw [x22 b, lval _ _ (x5 b)]
      exact csel_min _ _ _ (by omega) (by omega) hcd
    refine wA_q809l 0x3ca4 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 23#5) .LSL 0)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_mov_q809l rfl rfl) ?_
    refine wA_q809l 0x3ca8 (.addSubImm .W64 .SUBS .xzr (.gpr 23#5) 0x0c0#12 false)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_cmpImm rfl _) ?_
    refine wA_q809l 0x3cac (.bCond .CS 0xc#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide)
      (fun b => x_bcond_q809l .CS _ 0x1004cb8#64 ?_) ?_
    · rw [cond_cs]
      simp (disch := decide) only [rd_ne_q809l, rd_eq']
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [if_pos (by simp; omega)]; decide
    refine wA_q809l 0x3cb8 (.bl 0x46a8#64)
      (by decide +kernel) hX hc (fun b => by rw [fk_ra_q809l]; decide) (fun b => x_bl _) ?_
    refine Reach.done_q809l (fun b => Or.inl ⟨I.run b, by rw [fk_ra_q809l]; rfl, rfl⟩) ⟨fun b => rfl, ?_⟩
    refine Reach2.chunk hV hE (off := 0) (c := c) (cw := p.arg.ctr) (rs := 0x1004cbc#64)
      (I.tw hE _ _ _ _ (fun b => (((((((((((HiKeep.refl _).w 8#5 _ (by decide)).w 9#5 _ (by decide)).w
          4#5 _ (by decide)).w 8#5 _ (by decide)).w 0#5 _ (by decide)).w 1#5 _ (by decide)).w 3#5 _
          (by decide)).w 23#5 _ (by decide)).w 2#5 _ (by decide)).w 30#5 _ (by decide)))
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x19 b)
        (fun b => by simp (disch := decide) only [rd_ne_q809l]; exact x29 b)
        (fun b => Wrote.refl_q809l _ _))
      (fun b => rfl) (fun b => (rd_eq _ _ _).trans (by decide)) site_neon1 ne_neon1
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact (x20 b).trans (BitVec.add_zero _).symm)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact (x21 b).trans (BitVec.add_zero _).symm)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq, rd_eq']; rfl)
      (fun b => by simp (disch := decide) only [rd_ne_q809l, rd_eq]; exact x19 b)
      (fun b => by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; rw [x29 b]; bv_omega)
      (by show 192 ≤ c; omega) hc0 (by omega) (by omega) (fun b => H.cw b) (by simp) rfl
      (fun R IR hpcR hregs => post_first hE IR hpcR
          (fun b => (hregs b 19#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x19 b))
          (fun b => (hregs b 20#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x20 b))
          (fun b => (hregs b 21#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x21 b))
          (fun b => (hregs b 22#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']; exact x22 b))
          (fun b => (hregs b 23#5 (by decide) (by decide)).trans
            (by simp (disch := decide) only [tw, st, rd_ne_q809l, rd_eq']))
          hcd (hnext _) hexit)

end Q783
end

theorem solution : type_of% @Q783.c7_ok_q809l_oai := @Q783.c7_ok_q809l_oai

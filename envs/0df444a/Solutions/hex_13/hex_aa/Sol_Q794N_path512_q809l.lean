-- Prove2me | solution 1 for Q794N.path512_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:58.711947+00:00
-- url     : https://prove2.me/submissions/3005ba36-fffe-46d0-af69-d4b896950cfd

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e4.hex_0d.Thm_Q772_Poly_cmpf_c_q809l
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_a0.hex_5a.Thm_Q772_Poly_ex_bcond_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_c7.hex_a8.Thm_Q772_code_write64_q809l
import Theorems.hex_a8.hex_07.Thm_Q772_ext_read64_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
import Theorems.hex_fd.hex_70.Thm_Q772_read8_write64_in_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_3b.hex_fa.Thm_Q772_rwN_write64_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_12.hex_9b.Thm_Q783_ChN_canRead_rwN_q809l
import Theorems.hex_04.hex_c4.Thm_Q794N_RaOutN_at_q809l
import Theorems.hex_1a.hex_a1.Thm_Q794N_RaOutN_seg_q809l
import Theorems.hex_9c.hex_76.Thm_Q794N_dec_mi_q809l
import Theorems.hex_fe.hex_f3.Thm_Q794N_exit512_q809l
import Theorems.hex_4d.hex_6a.Thm_Q794N_foldl_mi_q809l
import Theorems.hex_61.hex_40.Thm_Q794N_gadd_q809l
import Theorems.hex_2b.hex_12.Thm_Q794N_gal_q809l
import Theorems.hex_19.hex_93.Thm_Q794N_grw_q809l
import Theorems.hex_14.hex_c6.Thm_Q794N_gw128_q809l
import Theorems.hex_25.hex_91.Thm_Q794N_kmi_q809l
import Theorems.hex_4f.hex_c6.Thm_Q794N_kstpQ_q809l
import Theorems.hex_87.hex_52.Thm_Q794N_lb_ar_q809l
import Theorems.hex_f5.hex_05.Thm_Q794N_mid512_q809l
import Theorems.hex_b3.hex_43.Thm_Q794N_setVr_vf_q809l
import Theorems.hex_a1.hex_0f.Thm_Q794N_setup512_q809l
import Theorems.hex_00.hex_01.Thm_Q794N_sh_of_q809l

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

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

/-! ## Loads and stores -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Alu
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem rotR_eq (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    x.rotateRight n = x.rotateLeft (32 - n) := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def]
  have e1 : n % 32 = n := Nat.mod_eq_of_lt h'
  have e2 : (32 - n) % 32 = 32 - n := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2, show 32 - (32 - n) = n by omega, BitVec.or_comm]

theorem extr_ror (x : BitVec 32) (n : Nat) (h : 0 < n) (h' : n < 32) :
    ((x ++ x) >>> n).truncate 32 = x.rotateRight n := by
  rw [BitVec.rotateRight_def, show n % 32 = n from Nat.mod_eq_of_lt h']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true,
    Bool.true_and]
  by_cases hn : n + i < 32
  · simp [hn, show i < 32 - n by omega]
  · simp [hn, show ¬ i < 32 - n by omega, BitVec.getLsbD_of_ge x (n + i) (by omega),
      show n + i - 32 = i - (32 - n) by omega]

theorem rd32 (s : State) (j : BitVec 5) (h : (j == 31#5) = false) :
    s.readReg .W32 (.gpr j) = (view s.regs j).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, view]

theorem tr_zx (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

theorem wok_inv (i : Instr) (h : wok i = true) :
    (∃ d n m : BitVec 5, i = .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ d n m : BitVec 5, i = .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0 ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ m ≠ 31#5) ∨
    (∃ (d n : BitVec 5) (lsb : Nat), i = .extr .W32 (.gpr d) (.gpr n) (.gpr n) lsb ∧
      d ≠ 31#5 ∧ n ≠ 31#5 ∧ 0 < lsb ∧ lsb < 32) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVZ (.gpr d) imm hw ∧ d ≠ 31#5) ∨
    (∃ (d : BitVec 5) (imm : BitVec 16) (hw : Nat), i = .moveWide .W32 .MOVK (.gpr d) imm hw ∧ d ≠ 31#5) := by
  unfold wok at h
  split at h
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩
  · rename_i d n m
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact Or.inr (Or.inl ⟨d, n, m, rfl, h.1.1, h.1.2, h.2⟩)
  · rename_i d n m lsb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hd, hn⟩, rfl⟩, h0, h32⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · rename_i d imm hw
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨d, imm, hw, rfl, by simpa using h⟩)))
  · cases h

theorem wexec (i : Instr) (hw : wok i = true) (s : State) :
    execInstPure i s = { s with
      regs := s.regs.write (wd i) ((alu i (view s.regs) (wd i)).zeroExtend 64), pc := s.pc + 4#64 } := by
  rcases wok_inv i hw with ⟨d, n, m, rfl, hd, hn, hm⟩ | ⟨d, n, m, rfl, hd, hn, hm⟩ |
    ⟨d, n, lsb, rfl, hd, hn, h0, h32⟩ | ⟨d, imm, hh, rfl, hd⟩ | ⟨d, imm, hh, rfl, hd⟩
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalAddSub .W32 .ADD ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64) none)
        = ((view s.regs n + view s.regs m).zeroExtend 64, none) := by
      have : (AddWithCarry32 (view s.regs n) (view s.regs m) false).1 = view s.regs n + view s.regs m := by
        unfold AddWithCarry32
        apply BitVec.eq_of_toNat_eq
        simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        have := (view s.regs n).isLt; have := (view s.regs m).isLt
        omega
      unfold evalAddSub
      simp only [tr_zx, Bool.false_eq_true, if_false, this]
    simp only [execInstPure, execAddSubShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hm' : (m == 31#5) = false := by simpa using hm
    have hd' : (d == 31#5) = false := by simpa using hd
    have e : shiftVal .W32 ((view s.regs m).zeroExtend 64) .LSL 0 = (view s.regs m).zeroExtend 64 := by
      simp [shiftVal, shift32, tr_zx]
    have a : (evalLogical .W32 .EOR ((view s.regs n).zeroExtend 64) ((view s.regs m).zeroExtend 64)
        s.pstate) = ((view s.regs n ^^^ view s.regs m).zeroExtend 64, none) := by
      have : ((view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64).truncate 32
          = view s.regs n ^^^ view s.regs m := by
        rw [show (view s.regs n).zeroExtend 64 ^^^ (view s.regs m).zeroExtend 64
          = (view s.regs n ^^^ view s.regs m).zeroExtend 64 from (BitVec.setWidth_xor ..).symm, tr_zx]
      unfold evalLogical
      simp only [this, Bool.false_eq_true, if_false]
    simp only [execInstPure, execLogicalShift, rd32 s n hn', rd32 s m hm', e, a, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd,
      if_true, tr_zx]
  · have hn' : (n == 31#5) = false := by simpa using hn
    have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg32 (.gpr n) = view s.regs n := by
      simp [CpuState.readReg32, CpuState.readReg64, hn', view]
    have e : (((view s.regs n ++ view s.regs n : BitVec 64) >>> (lsb % 32)).truncate 32)
        = (view s.regs n).rotateLeft (32 - lsb) := by
      rw [Nat.mod_eq_of_lt h32, extr_ror _ _ h0 h32, rotR_eq _ _ h0 h32]
    simp only [execInstPure, r, e, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd',
      Bool.false_eq_true, if_false, wd, alu, upd, if_true, tr_zx]
  · have hd' : (d == 31#5) = false := by simpa using hd
    simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]
  · have hd' : (d == 31#5) = false := by simpa using hd
    have r : s.readReg .W32 (.gpr d) = (view s.regs d).zeroExtend 64 := rd32 s d hd'
    simp only [execInstPure, execMoveWide, r, CpuState.writeReg, CpuState.writeReg64,
      CpuState.advancePC, hd', Bool.false_eq_true, if_false, wd, alu, upd, if_true]

end Q772
end

section
-- module Solutions.Q809L.Q772.ChachaRound
/-!
# ChaCha20_ctr32_nohw: the scalar double round (0x1009064 .. 0x10091e0) is `innerBlock`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

theorem nbody_wok : nbody.all wok = true := by decide +kernel

theorem nbody_eq (f : BitVec 5 → BitVec 32) :
    nvec (nbody.foldl (fun f i => alu i f) f) = innerBlock (nvec f) := by
  unfold nvec nbody
  obtain ⟨x5, hx5⟩ : ∃ v, v = f 5#5 := ⟨_, rfl⟩
  obtain ⟨x6, hx6⟩ : ∃ v, v = f 6#5 := ⟨_, rfl⟩
  obtain ⟨x7, hx7⟩ : ∃ v, v = f 7#5 := ⟨_, rfl⟩
  obtain ⟨x8, hx8⟩ : ∃ v, v = f 8#5 := ⟨_, rfl⟩
  obtain ⟨x9, hx9⟩ : ∃ v, v = f 9#5 := ⟨_, rfl⟩
  obtain ⟨x10, hx10⟩ : ∃ v, v = f 10#5 := ⟨_, rfl⟩
  obtain ⟨x11, hx11⟩ : ∃ v, v = f 11#5 := ⟨_, rfl⟩
  obtain ⟨x12, hx12⟩ : ∃ v, v = f 12#5 := ⟨_, rfl⟩
  obtain ⟨x13, hx13⟩ : ∃ v, v = f 13#5 := ⟨_, rfl⟩
  obtain ⟨x14, hx14⟩ : ∃ v, v = f 14#5 := ⟨_, rfl⟩
  obtain ⟨x15, hx15⟩ : ∃ v, v = f 15#5 := ⟨_, rfl⟩
  obtain ⟨x16, hx16⟩ : ∃ v, v = f 16#5 := ⟨_, rfl⟩
  obtain ⟨x17, hx17⟩ : ∃ v, v = f 17#5 := ⟨_, rfl⟩
  obtain ⟨x19, hx19⟩ : ∃ v, v = f 19#5 := ⟨_, rfl⟩
  obtain ⟨x20, hx20⟩ : ∃ v, v = f 20#5 := ⟨_, rfl⟩
  obtain ⟨x21, hx21⟩ : ∃ v, v = f 21#5 := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v, v = x5 + x9 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = x6 + x10 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = x7 + x11 := ⟨_, rfl⟩
  obtain ⟨v3, hv3⟩ : ∃ v, v = x8 + x12 := ⟨_, rfl⟩
  obtain ⟨v4, hv4⟩ : ∃ v, v = x17 ^^^ v0 := ⟨_, rfl⟩
  obtain ⟨v5, hv5⟩ : ∃ v, v = x19 ^^^ v1 := ⟨_, rfl⟩
  obtain ⟨v6, hv6⟩ : ∃ v, v = x20 ^^^ v2 := ⟨_, rfl⟩
  obtain ⟨v7, hv7⟩ : ∃ v, v = x21 ^^^ v3 := ⟨_, rfl⟩
  obtain ⟨v8, hv8⟩ : ∃ v, v = BitVec.rotateLeft v4 16 := ⟨_, rfl⟩
  obtain ⟨v9, hv9⟩ : ∃ v, v = BitVec.rotateLeft v5 16 := ⟨_, rfl⟩
  obtain ⟨v10, hv10⟩ : ∃ v, v = BitVec.rotateLeft v6 16 := ⟨_, rfl⟩
  obtain ⟨v11, hv11⟩ : ∃ v, v = BitVec.rotateLeft v7 16 := ⟨_, rfl⟩
  obtain ⟨v12, hv12⟩ : ∃ v, v = x13 + v8 := ⟨_, rfl⟩
  obtain ⟨v13, hv13⟩ : ∃ v, v = x14 + v9 := ⟨_, rfl⟩
  obtain ⟨v14, hv14⟩ : ∃ v, v = x15 + v10 := ⟨_, rfl⟩
  obtain ⟨v15, hv15⟩ : ∃ v, v = x16 + v11 := ⟨_, rfl⟩
  obtain ⟨v16, hv16⟩ : ∃ v, v = x9 ^^^ v12 := ⟨_, rfl⟩
  obtain ⟨v17, hv17⟩ : ∃ v, v = x10 ^^^ v13 := ⟨_, rfl⟩
  obtain ⟨v18, hv18⟩ : ∃ v, v = x11 ^^^ v14 := ⟨_, rfl⟩
  obtain ⟨v19, hv19⟩ : ∃ v, v = x12 ^^^ v15 := ⟨_, rfl⟩
  obtain ⟨v20, hv20⟩ : ∃ v, v = BitVec.rotateLeft v16 12 := ⟨_, rfl⟩
  obtain ⟨v21, hv21⟩ : ∃ v, v = BitVec.rotateLeft v17 12 := ⟨_, rfl⟩
  obtain ⟨v22, hv22⟩ : ∃ v, v = BitVec.rotateLeft v18 12 := ⟨_, rfl⟩
  obtain ⟨v23, hv23⟩ : ∃ v, v = BitVec.rotateLeft v19 12 := ⟨_, rfl⟩
  obtain ⟨v24, hv24⟩ : ∃ v, v = v0 + v20 := ⟨_, rfl⟩
  obtain ⟨v25, hv25⟩ : ∃ v, v = v1 + v21 := ⟨_, rfl⟩
  obtain ⟨v26, hv26⟩ : ∃ v, v = v2 + v22 := ⟨_, rfl⟩
  obtain ⟨v27, hv27⟩ : ∃ v, v = v3 + v23 := ⟨_, rfl⟩
  obtain ⟨v28, hv28⟩ : ∃ v, v = v8 ^^^ v24 := ⟨_, rfl⟩
  obtain ⟨v29, hv29⟩ : ∃ v, v = v9 ^^^ v25 := ⟨_, rfl⟩
  obtain ⟨v30, hv30⟩ : ∃ v, v = v10 ^^^ v26 := ⟨_, rfl⟩
  obtain ⟨v31, hv31⟩ : ∃ v, v = v11 ^^^ v27 := ⟨_, rfl⟩
  obtain ⟨v32, hv32⟩ : ∃ v, v = BitVec.rotateLeft v28 8 := ⟨_, rfl⟩
  obtain ⟨v33, hv33⟩ : ∃ v, v = BitVec.rotateLeft v29 8 := ⟨_, rfl⟩
  obtain ⟨v34, hv34⟩ : ∃ v, v = BitVec.rotateLeft v30 8 := ⟨_, rfl⟩
  obtain ⟨v35, hv35⟩ : ∃ v, v = BitVec.rotateLeft v31 8 := ⟨_, rfl⟩
  obtain ⟨v36, hv36⟩ : ∃ v, v = v12 + v32 := ⟨_, rfl⟩
  obtain ⟨v37, hv37⟩ : ∃ v, v = v13 + v33 := ⟨_, rfl⟩
  obtain ⟨v38, hv38⟩ : ∃ v, v = v14 + v34 := ⟨_, rfl⟩
  obtain ⟨v39, hv39⟩ : ∃ v, v = v15 + v35 := ⟨_, rfl⟩
  obtain ⟨v40, hv40⟩ : ∃ v, v = v20 ^^^ v36 := ⟨_, rfl⟩
  obtain ⟨v41, hv41⟩ : ∃ v, v = v21 ^^^ v37 := ⟨_, rfl⟩
  obtain ⟨v42, hv42⟩ : ∃ v, v = v22 ^^^ v38 := ⟨_, rfl⟩
  obtain ⟨v43, hv43⟩ : ∃ v, v = v23 ^^^ v39 := ⟨_, rfl⟩
  obtain ⟨v44, hv44⟩ : ∃ v, v = BitVec.rotateLeft v40 7 := ⟨_, rfl⟩
  obtain ⟨v45, hv45⟩ : ∃ v, v = BitVec.rotateLeft v41 7 := ⟨_, rfl⟩
  obtain ⟨v46, hv46⟩ : ∃ v, v = BitVec.rotateLeft v42 7 := ⟨_, rfl⟩
  obtain ⟨v47, hv47⟩ : ∃ v, v = BitVec.rotateLeft v43 7 := ⟨_, rfl⟩
  obtain ⟨v48, hv48⟩ : ∃ v, v = v24 + v45 := ⟨_, rfl⟩
  obtain ⟨v49, hv49⟩ : ∃ v, v = v25 + v46 := ⟨_, rfl⟩
  obtain ⟨v50, hv50⟩ : ∃ v, v = v26 + v47 := ⟨_, rfl⟩
  obtain ⟨v51, hv51⟩ : ∃ v, v = v27 + v44 := ⟨_, rfl⟩
  obtain ⟨v52, hv52⟩ : ∃ v, v = v35 ^^^ v48 := ⟨_, rfl⟩
  obtain ⟨v53, hv53⟩ : ∃ v, v = v32 ^^^ v49 := ⟨_, rfl⟩
  obtain ⟨v54, hv54⟩ : ∃ v, v = v33 ^^^ v50 := ⟨_, rfl⟩
  obtain ⟨v55, hv55⟩ : ∃ v, v = v34 ^^^ v51 := ⟨_, rfl⟩
  obtain ⟨v56, hv56⟩ : ∃ v, v = BitVec.rotateLeft v52 16 := ⟨_, rfl⟩
  obtain ⟨v57, hv57⟩ : ∃ v, v = BitVec.rotateLeft v53 16 := ⟨_, rfl⟩
  obtain ⟨v58, hv58⟩ : ∃ v, v = BitVec.rotateLeft v54 16 := ⟨_, rfl⟩
  obtain ⟨v59, hv59⟩ : ∃ v, v = BitVec.rotateLeft v55 16 := ⟨_, rfl⟩
  obtain ⟨v60, hv60⟩ : ∃ v, v = v38 + v56 := ⟨_, rfl⟩
  obtain ⟨v61, hv61⟩ : ∃ v, v = v39 + v57 := ⟨_, rfl⟩
  obtain ⟨v62, hv62⟩ : ∃ v, v = v36 + v58 := ⟨_, rfl⟩
  obtain ⟨v63, hv63⟩ : ∃ v, v = v37 + v59 := ⟨_, rfl⟩
  obtain ⟨v64, hv64⟩ : ∃ v, v = v45 ^^^ v60 := ⟨_, rfl⟩
  obtain ⟨v65, hv65⟩ : ∃ v, v = v46 ^^^ v61 := ⟨_, rfl⟩
  obtain ⟨v66, hv66⟩ : ∃ v, v = v47 ^^^ v62 := ⟨_, rfl⟩
  obtain ⟨v67, hv67⟩ : ∃ v, v = v44 ^^^ v63 := ⟨_, rfl⟩
  obtain ⟨v68, hv68⟩ : ∃ v, v = BitVec.rotateLeft v64 12 := ⟨_, rfl⟩
  obtain ⟨v69, hv69⟩ : ∃ v, v = BitVec.rotateLeft v65 12 := ⟨_, rfl⟩
  obtain ⟨v70, hv70⟩ : ∃ v, v = BitVec.rotateLeft v66 12 := ⟨_, rfl⟩
  obtain ⟨v71, hv71⟩ : ∃ v, v = BitVec.rotateLeft v67 12 := ⟨_, rfl⟩
  obtain ⟨v72, hv72⟩ : ∃ v, v = v48 + v68 := ⟨_, rfl⟩
  obtain ⟨v73, hv73⟩ : ∃ v, v = v49 + v69 := ⟨_, rfl⟩
  obtain ⟨v74, hv74⟩ : ∃ v, v = v50 + v70 := ⟨_, rfl⟩
  obtain ⟨v75, hv75⟩ : ∃ v, v = v51 + v71 := ⟨_, rfl⟩
  obtain ⟨v76, hv76⟩ : ∃ v, v = v56 ^^^ v72 := ⟨_, rfl⟩
  obtain ⟨v77, hv77⟩ : ∃ v, v = v57 ^^^ v73 := ⟨_, rfl⟩
  obtain ⟨v78, hv78⟩ : ∃ v, v = v58 ^^^ v74 := ⟨_, rfl⟩
  obtain ⟨v79, hv79⟩ : ∃ v, v = v59 ^^^ v75 := ⟨_, rfl⟩
  obtain ⟨v80, hv80⟩ : ∃ v, v = BitVec.rotateLeft v76 8 := ⟨_, rfl⟩
  obtain ⟨v81, hv81⟩ : ∃ v, v = BitVec.rotateLeft v77 8 := ⟨_, rfl⟩
  obtain ⟨v82, hv82⟩ : ∃ v, v = BitVec.rotateLeft v78 8 := ⟨_, rfl⟩
  obtain ⟨v83, hv83⟩ : ∃ v, v = BitVec.rotateLeft v79 8 := ⟨_, rfl⟩
  obtain ⟨v84, hv84⟩ : ∃ v, v = v60 + v80 := ⟨_, rfl⟩
  obtain ⟨v85, hv85⟩ : ∃ v, v = v61 + v81 := ⟨_, rfl⟩
  obtain ⟨v86, hv86⟩ : ∃ v, v = v62 + v82 := ⟨_, rfl⟩
  obtain ⟨v87, hv87⟩ : ∃ v, v = v63 + v83 := ⟨_, rfl⟩
  obtain ⟨v88, hv88⟩ : ∃ v, v = v68 ^^^ v84 := ⟨_, rfl⟩
  obtain ⟨v89, hv89⟩ : ∃ v, v = v69 ^^^ v85 := ⟨_, rfl⟩
  obtain ⟨v90, hv90⟩ : ∃ v, v = v70 ^^^ v86 := ⟨_, rfl⟩
  obtain ⟨v91, hv91⟩ : ∃ v, v = v71 ^^^ v87 := ⟨_, rfl⟩
  obtain ⟨v92, hv92⟩ : ∃ v, v = BitVec.rotateLeft v88 7 := ⟨_, rfl⟩
  obtain ⟨v93, hv93⟩ : ∃ v, v = BitVec.rotateLeft v89 7 := ⟨_, rfl⟩
  obtain ⟨v94, hv94⟩ : ∃ v, v = BitVec.rotateLeft v90 7 := ⟨_, rfl⟩
  obtain ⟨v95, hv95⟩ : ∃ v, v = BitVec.rotateLeft v91 7 := ⟨_, rfl⟩
  simp (config := {decide := true}) only [List.foldl_cons, List.foldl_nil, alu, upd, BitVec.reduceEq, if_true, if_false, reduceIte, Nat.reduceSub, ← hx5, ← hx6, ← hx7, ← hx8, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx19, ← hx20, ← hx21, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]
  simp (config := {decide := true}) only [innerBlock, qround, quarterRound, List.set, List.getElem!_cons_zero,
    List.getElem!_cons_succ, ← hx5, ← hx6, ← hx7, ← hx8, ← hx9, ← hx10, ← hx11, ← hx12, ← hx13, ← hx14, ← hx15, ← hx16, ← hx17, ← hx19, ← hx20, ← hx21, ← hv0, ← hv1, ← hv2, ← hv3, ← hv4, ← hv5, ← hv6, ← hv7, ← hv8, ← hv9, ← hv10, ← hv11, ← hv12, ← hv13, ← hv14, ← hv15, ← hv16, ← hv17, ← hv18, ← hv19, ← hv20, ← hv21, ← hv22, ← hv23, ← hv24, ← hv25, ← hv26, ← hv27, ← hv28, ← hv29, ← hv30, ← hv31, ← hv32, ← hv33, ← hv34, ← hv35, ← hv36, ← hv37, ← hv38, ← hv39, ← hv40, ← hv41, ← hv42, ← hv43, ← hv44, ← hv45, ← hv46, ← hv47, ← hv48, ← hv49, ← hv50, ← hv51, ← hv52, ← hv53, ← hv54, ← hv55, ← hv56, ← hv57, ← hv58, ← hv59, ← hv60, ← hv61, ← hv62, ← hv63, ← hv64, ← hv65, ← hv66, ← hv67, ← hv68, ← hv69, ← hv70, ← hv71, ← hv72, ← hv73, ← hv74, ← hv75, ← hv76, ← hv77, ← hv78, ← hv79, ← hv80, ← hv81, ← hv82, ← hv83, ← hv84, ← hv85, ← hv86, ← hv87, ← hv88, ← hv89, ← hv90, ← hv91, ← hv92, ← hv93, ← hv94, ← hv95]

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

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

theorem iter_succ (n : Nat) (st : List (BitVec 32)) : iter (n + 1) st = innerBlock (iter n st) := by
  simp [iter, List.range_succ]

theorem dec_of {o : Nat} {is : List Instr}
    (h : (List.range is.length).map (fun n => decode (word (o + 4 * n))) = is.map some) :
    ∀ n (hn : n < is.length), decode (word (o + 4 * n)) = some is[n] := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

end Q772
end

section
-- module Solutions.Q809L.Q772.CopyBase
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

variable {d s : BitVec 64} {n : Nat} {M0 M : Memory} {C : Nat → Prop}

/-! ## Bytes of words -/

/-! ## Stores of loaded source bytes -/

theorem off_of_out (d : BitVec 64) (o k j : Nat) (h : j < o ∨ o + k ≤ j) (ho : o + k < 2 ^ 63)
    (hj : j < 2 ^ 63) : Off (d + BitVec.ofNat 64 j) (d + BitVec.ofNat 64 o) k := by
  unfold Off
  have e : d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 o)
      = BitVec.ofNat 64 j - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyStep
attribute [-simp] _root_.Q772.Poly.setPs_m _root_.Q772.Poly.setPs_ps _root_.Q772.Poly.setPs_r _root_.Q772.Poly.setPs_sp _root_.Q772.Poly.setPs_v _root_.Q772.Poly.setR_ps _root_.Q772.Poly.setSp_m _root_.Q772.Poly.setSp_r _root_.Q772.Poly.setSp_sp _root_.Q772.Poly.setSp_v
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem set_same (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : set r d x d = x := by
  simp [set]

theorem set_ne (r : BitVec 5 → BitVec 64) {d i : BitVec 5} (x : BitVec 64) (h : i ≠ d) :
    set r d x i = r i := by simp [set, h]

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem toNat_zx (x : BitVec 32) : (zx x).toNat = x.toNat := by
  unfold zx
  rw [BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_lo32 (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

theorem addc32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r32 (h : (n == 31#5) = false) :
    (mk E V pc).readReg .W32 (.gpr n) = zx (lo32 (V.r n)) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, Bool.false_eq_true,
    if_false]
  rfl

theorem w32 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W32 (.gpr d) x).advancePC
      = mk E (setR V d (zx (lo32 x))) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

theorem ex_addi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n + imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_subi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n - imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, subc64]
  exact w64 E V pc pc' d _ hd hpc

include hm

theorem ex_add32 (a : Nat) (x : BitVec 32) (hx : x = lo32 (V.r n) + (lo32 (V.r m) <<< (a % 32))) :
    execInstPure (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL a = zx (lo32 (V.r m) <<< (a % 32)) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL a) = _
    rw [lo32_zx_q809l]; rfl
  simp only [execInstPure, execAddSubShift, r32 E V pc n hn, r32 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false]
  rw [w32 E V pc pc' d _ hd hpc]
  show mk E (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx (lo32 (V.r n))))
    (lo32 (zx (lo32 (V.r m) <<< (a % 32)))) false).1)))) pc' = _
  rw [lo32_zx_q809l, lo32_zx_q809l, lo32_zx_q809l, addc32, hx]

theorem ex_add64 :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r n + V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64_q809l E V pc n hn, r64_q809l E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyRep
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

theorem len_rb (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem slice_rb (m : Memory) (a : BitVec 64) (n i k : Nat) (h : i + k ≤ n) :
    ((readBytes m a n).drop i).take k = readBytes m (a + BitVec.ofNat 64 i) k := by
  apply List.ext_getElem
  · simp [len_rb]; omega
  · intro j h1 h2
    simp [readBytes, BitVec.ofNat_add, BitVec.add_assoc]

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

theorem rb_add (m : Memory) (a : BitVec 64) (n k : Nat) :
    readBytes m a (n + k) = readBytes m a n ++ readBytes m (a + BitVec.ofNat 64 n) k := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show m.read8 (a + BitVec.ofNat 64 (n + j)) = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyInit
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem alSp (E : State) (V : Vw) (pc off : BitVec 64) (h : (V.sp &&& 0b1111#64) = 0#64) :
    checkAddrSPAligned (mk E V pc) (.Offset .sp off) = true := by
  show ((V.sp &&& 0b1111#64) == 0#64) = true
  rw [h]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyCopy
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem ex_subsi (E : State) (V : Vw) (pc : BitVec 64) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setPs (setR V d (V.r n - imm.zeroExtend 64)) (cmpf (V.r n) (imm.zeroExtend 64)))
        (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64_q809l E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, CpuState.writeReg, CpuState.writeReg64, hd, sub_res]
  rfl

/-! ## Copies into the buffer -/

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwBase
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

theorem ne31 {d : BitVec 5} (h : (d != 31#5) = true) : (d == 31#5) = false := by
  simpa using h

theorem op_exec (o : Op) (h : o.ok = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure o.instr (mk E V pc) = mk E (o.f V) (pc + 4#64) := by
  cases o with
  | movw d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W32 .xzr = 0#64 := rfl
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, z, r32 E V pc m (ne31 h.2), s,
      evalLogical, BitVec.zero_or, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1) rfl]
    congr 3
    apply BitVec.eq_of_toNat_eq
    simp only [lo32, zx, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    omega
  | lsr32 d n =>
    simp only [Op.ok, Bool.and_eq_true] at h
    simp only [Op.instr, Op.f, execInstPure, execBitfield, r64_q809l E V pc n (ne31 h.2), evalBitfield]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | movz d imm =>
    simp only [Op.ok] at h
    simp only [Op.instr, Op.f, execInstPure, execMoveWide]
    rw [w64 E V pc (pc + 4#64) d _ (ne31 h) rfl]
    simp
  | addi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_addi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | subi d n imm =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_subi64 E V pc (pc + 4#64) d n (ne31 h.1) (ne31 h.2) rfl imm
  | add32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add32 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl 0 _
      (by simp)
  | addLsr d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSR 32 = V.r m >>> 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | addLsl d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 32 = V.r m <<< 32 := rfl
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalAddSub, Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | add64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    exact ex_add64 E V pc (pc + 4#64) d n m (ne31 h.1.1) (ne31 h.1.2) (ne31 h.2) rfl
  | eor64 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r64_q809l E V pc n (ne31 h.1.2),
      r64_q809l E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl
  | eor32 d n m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSL 0 = zx (lo32 (V.r m)) := by
      show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSL 0) = _
      rw [lo32_zx_q809l]; simp [shift32]
    simp only [Op.instr, Op.f, execInstPure, execLogicalShift, r32 E V pc n (ne31 h.1.2),
      r32 E V pc m (ne31 h.2), s, evalLogical, Bool.false_eq_true, if_false]
    rw [w32 E V pc (pc + 4#64) d _ (ne31 h.1.1) rfl]
    congr 3
    have e : zx (lo32 (V.r n)) ^^^ zx (lo32 (V.r m)) = zx (lo32 (V.r n) ^^^ lo32 (V.r m)) :=
      (BitVec.setWidth_xor ..).symm
    rw [e, show BitVec.truncate 32 (zx (lo32 (V.r n) ^^^ lo32 (V.r m))) = _ from lo32_zx_q809l _]
    exact lo32_zx_q809l _
  | neg d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have z : (mk E V pc).readReg .W64 .xzr = 0#64 := rfl
    have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
      show V.r m <<< (0 % 64) = V.r m
      exact BitVec.shiftLeft_zero _
    simp only [Op.instr, Op.f, execInstPure, execAddSubShift, z, r64_q809l E V pc m (ne31 h.2), s,
      evalAddSub, Bool.false_eq_true, if_false, if_true, subc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | addSp d m =>
    simp only [Op.ok, Bool.and_eq_true] at h
    have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
    have e : extendVal .W64 ((mk E V pc).readReg64 (.gpr m)) .UXTX 0 = V.r m := by
      show extendVal .W64 ((mk E V pc).readReg .W64 (.gpr m)) .UXTX 0 = _
      rw [r64_q809l E V pc m (ne31 h.2)]
      simp [extendVal]
    simp only [Op.instr, Op.f, execInstPure, execAddSubExt, r, e, evalAddSub,
      Bool.false_eq_true, if_false, addc64]
    exact w64 E V pc (pc + 4#64) d _ (ne31 h.1) rfl
  | nop => rfl

theorem op_cov (o : Op) : isDitCovered o.instr = true ∧ (∀ s s' : State, instEffectsBase s s' o.instr = []) ∧
    o.instr ≠ .system false 0#16 := by
  cases o <;> exact ⟨rfl, fun _ _ => rfl, by simp [Op.instr]⟩

/-- Run a block of register-only instructions. -/
theorem kops {E : Bool → State} (hR : Run E s₀) (l : List Op) (hok : l.all Op.ok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V op => op.f V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q)
    (hsp : ∀ op ∈ l, ∀ W : Vw, (op.f W).sp = W.sp ∧ (op.f W).m = W.m) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons op l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := op_cov op
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := hsp op List.mem_cons_self
    refine kpure_q809l hR (fun b => op.f (V b)) pcv (pcv + 4#64) o op.instr (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => op_exec op hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
      (fun b hb => by rw [(hs (V b)).1]; exact hb)
    refine ih hok.2 (o + 4) (pcv + 4#64) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => by rw [(hs (V b)).2]; exact hc b) (fun b n hn => ?_) ?_
      (fun op' h' => hsp op' (List.mem_cons_of_mem _ h'))
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
    · have e : pcv + 4#64 + BitVec.ofNat 64 (4 * l.length)
          = pcv + BitVec.ofNat 64 (4 * (op :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

theorem dec_ops (o : Nat) (l : List Op)
    (h : (List.range l.length).map (fun n => decode (word (o + 4 * n))) = l.map (fun op => some op.instr)) :
    ∀ n (hn : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr := by
  intro n hn
  have := congrArg (fun l => l[n]?) h
  simpa [hn] using this

theorem op_sp_m : ∀ (op : Op) (W : Vw), (op.f W).sp = W.sp ∧ (op.f W).m = W.m := by
  intro op W; cases op <;> exact ⟨rfl, rfl⟩

/-! ## Memory instructions -/

theorem kldpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 8, .memRead (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem kstpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (r1 r2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hv1 : ∀ b, (V b).r r1 = v1 b) (hv2 : ∀ b, (V b).r r2 = v2 b)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true :=
    fun b => canWrite_rw_q809l (hw2 b)
  have rv : ∀ b (j : BitVec 5), (j == 31#5) = false →
      (mk (E b) (V b) pcv).readReg64 (.gpr j) = (V b).r j := fun b j hj => r64_q809l _ _ _ j hj
  have wz : ∀ (mm : Memory) (a x : BitVec 64), mm.writeSized .X64 a x = mm.write64 a x :=
    fun _ _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rv b r1 h1, rv b r2 h2, wz, hv1 b, hv2 b,
      hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Other register and control instructions -/

theorem ex_cbnz (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (tgt : BitVec 64) (ht : tgt = if V.r n = 0#64 then pc + 4#64 else pc + off) :
    execInstPure (.cbz .W64 true (.gpr n) off) (mk E V pc) = mk E V tgt := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = V.r n := r64_q809l E V pc n h
  by_cases z : V.r n = 0#64
  · rw [if_pos z] at ht
    simp only [execInstPure, e, z, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true,
      if_true, if_false, ht]
    rfl
  · rw [if_neg z] at ht
    have z' : (V.r n == 0#64) = false := by simpa using z
    simp only [execInstPure, e, z', if_true, ht]
    rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwRound
/-!
# q783 `ChaCha20_ctr32_nohw`: the ten double rounds (`0x1009060 .. 0x10091e4`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem iter_inner (n : Nat) (x : List (BitVec 32)) :
    Q772.iter n (innerBlock x) = Q772.iter (n + 1) x := by
  induction n with
  | zero => simp [Q772.iter]
  | succ n ih => rw [iter_succ, ih, ← iter_succ]

theorem nbody_dest : ∀ i ∈ nbody, wd i ∈ wregs := by
  have : nbody.all (fun i => decide (wd i ∈ wregs)) = true := by decide +kernel
  intro i hi
  simpa using List.all_eq_true.mp this i hi

theorem nbody_all : ∀ j ∈ wregs, ∃ i ∈ nbody, wd i = j := by
  have : wregs.all (fun j => nbody.any (fun i => wd i == j)) = true := by decide +kernel
  intro j hj
  have := List.all_eq_true.mp this j hj
  simpa using this

theorem nv_set4 (r : BitVec 5 → BitVec 64) (x : BitVec 64) : nv (set r 4#5 x) = nv r := by
  simp (config := { decide := true }) only [nv, nvec, Poly.set, if_false]

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwSpec
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

theorem toNat_pk (a b : BitVec 32) : (pk a b).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  unfold pk
  rw [toNat_append']
  omega

theorem lo32_pk (a b : BitVec 32) : lo32 (pk a b) = a := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lo32, toNat_pk]
  have := a.isLt
  omega

theorem hi_pk (a b : BitVec 32) : pk a b >>> 32 = zx b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_pk, toNat_zx, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  omega

theorem merge (a b : BitVec 32) (y : BitVec 64) :
    zx a + ((zx b + (y >>> 32)) <<< 32) = pk a (b + lo32 (y >>> 32)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, toNat_zx, toNat_zx,
    BitVec.toNat_add, toNat_lo32, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := a.isLt
  have := b.isLt
  have := y.isLt
  omega

/-! ## The encryption, one block at a time -/

theorem enc_cons (key nonce P : List (BitVec 8)) (ctr : BitVec 32) (hP : P ≠ []) :
    chacha20Encrypt key ctr nonce P =
      xorBytes (P.take 64) (chacha20Block key ctr nonce) ++
        chacha20Encrypt key (ctr + 1#32) nonce (P.drop 64) := by
  unfold chacha20Encrypt
  generalize chacha20Block = F
  have hl : 0 < P.length := List.length_pos_iff.mpr hP
  have e : (P.length + 63) / 64 = ((P.drop 64).length + 63) / 64 + 1 := by
    rw [List.length_drop]; omega
  rw [e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have c0 : ctr + BitVec.ofNat 32 0 = ctr := BitVec.add_zero _
  rw [Nat.mul_zero, List.drop_zero, c0]
  congr 1
  unfold List.flatMap
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.drop_drop, show 64 * (j + 1) = 64 + 64 * j by omega, BitVec.add_assoc]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem xorBytes_len (xs ks : List (BitVec 8)) (h : xs.length ≤ ks.length) :
    (xorBytes xs ks).length = xs.length := by
  simp [xorBytes, List.length_zipWith]; omega

/-- The block output from the final words. -/
theorem block_eq (key nonce : List (BitVec 8)) (ctr : BitVec 32) :
    chacha20Block key ctr nonce =
      serialize (List.zipWith (· + ·) (Q772.iter 10 (initState key ctr nonce)) (initState key ctr nonce)) := rfl

theorem serialize_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    serialize (w :: ws) = le4 w ++ serialize ws := by
  simp [serialize, le4]

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem initState_eq (K N : List (BitVec 8)) (c : BitVec 32) : initState K c N =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32, leWord K 0, leWord K 1, leWord K 2,
      leWord K 3, leWord K 4, leWord K 5, leWord K 6, leWord K 7, c, leWord N 0, leWord N 1,
      leWord N 2] := rfl

theorem st16 (S : List (BitVec 32)) (h : S.length = 16) :
    S = [S.getD 0 0, S.getD 1 0, S.getD 2 0, S.getD 3 0, S.getD 4 0, S.getD 5 0, S.getD 6 0,
      S.getD 7 0, S.getD 8 0, S.getD 9 0, S.getD 10 0, S.getD 11 0, S.getD 12 0, S.getD 13 0,
      S.getD 14 0, S.getD 15 0] := by
  match S, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ => rfl

theorem initState_len (K N : List (BitVec 8)) (c : BitVec 32) : (initState K c N).length = 16 := by
  simp [initState, leWords, constants]

theorem iter_len (n : Nat) (S : List (BitVec 32)) (h : S.length = 16) : (Q772.iter n S).length = 16 := by
  induction n with
  | zero => simpa [Q772.iter] using h
  | succ n ih => rw [iter_succ]; simp only [innerBlock, qround, List.length_set]; exact ih

/-- The merged keystream from the registers after the final additions. -/
theorem ks_regs (R S : List (BitVec 32)) (hR : R.length = 16) (hS : S.length = 16) (q : Nat) (hq : q < 8) :
    sw (List.zipWith (· + ·) R S) q = pk (R.getD (2 * q) 0 + S.getD (2 * q) 0) (R.getD (2 * q + 1) 0 + S.getD (2 * q + 1) 0) := by
  rw [st16 R hR, st16 S hS]
  obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | rfl

theorem sreg_ok : ∀ j ∈ sreg, j ∉ wregs ∧ j ≠ 4#5 ∧ j ≠ 2#5 := by decide

theorem ks_q (a b y : BitVec 64) (ra rb s0 s1 : BitVec 32) (ha : lo32 a = ra) (hb : b = zx rb)
    (hy : y = pk s0 s1) : zx (lo32 a + lo32 y) + ((b + (y >>> 32)) <<< 32) = pk (ra + s0) (rb + s1) := by
  subst ha hb hy
  rw [merge, lo32_pk, hi_pk, lo32_zx_q809l]

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem adr_eq (A : BitVec 64) (j : Nat) (hj : j < 8) : adr A j = A + BitVec.ofNat 64 (8 * j) := by
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | rfl
    | (show A = _; simp)
    | (show A + BitVec.ofNat 64 _ + BitVec.ofNat 64 8 = _; rw [Cx.fadd_q809l])

theorem rd_wpre (m : Memory) (O : BitVec 64) (D : Nat → BitVec 64) (k : Nat) (hk : k < 64) :
    ∀ t, t ≤ 8 → (wpre m O D t).read8 (O + BitVec.ofNat 64 k) =
      if k / 8 < t then (D (k / 8)).extractLsb' (8 * (k % 8)) 8 else m.read8 (O + BitVec.ofNat 64 k) := by
  intro t ht
  induction t with
  | zero => simp [wpre]
  | succ t ih =>
    show ((wpre m O D t).write64 (adr O t) (D t)).read8 _ = _
    rw [adr_eq _ _ (by omega)]
    by_cases e : k / 8 = t
    · have ea : O + BitVec.ofNat 64 k = O + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 (k % 8) := by
        rw [Cx.fadd_q809l]; congr 2; omega
      rw [ea, read8_write64_in_q809l _ _ _ _ (by omega), if_pos (by omega), e]
    · rw [read8_write64_off_q809l _ _ _ _ (off_of_out O (8 * t) 8 k (by omega) (by omega) (by omega)), ih (by omega)]
      by_cases h2 : k / 8 < t
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]

theorem ser_get (L : List (BitVec 32)) : ∀ k, k < 4 * L.length →
    (serialize L).getD k 0 = (L.getD (k / 4) 0).extractLsb' (8 * (k % 4)) 8 := by
  induction L with
  | nil => intro k hk; simp at hk
  | cons w ws ih =>
    intro k hk
    rw [serialize_cons]
    by_cases h4 : k < 4
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [le4]; omega)]
      simp [le4, h4, Nat.div_eq_of_lt h4, Nat.mod_eq_of_lt h4]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [le4]; omega)]
      simp only [le4, List.length_map, List.length_range]
      rw [← List.getD_eq_getElem?_getD, ih (k - 4) (by simp at hk; omega)]
      have e1 : k / 4 = (k - 4) / 4 + 1 := by omega
      have e2 : k % 4 = (k - 4) % 4 := by omega
      rw [e1, e2]; rfl

theorem blk_len (key nonce : List (BitVec 8)) (c : BitVec 32) : (chacha20Block key c nonce).length = 64 := by
  have hs : ∀ l, (serialize l).length = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons w ws ih => rw [serialize_cons, List.length_append, ih]; simp [le4]; omega
  rw [block_eq, hs, List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; rfl

theorem enc_drop (key nonce P : List (BitVec 8)) (ctr : BitVec 32) : ∀ i, 64 * i ≤ P.length →
    (chacha20Encrypt key ctr nonce P).drop (64 * i) = chacha20Encrypt key (ctr + BitVec.ofNat 32 i) nonce (P.drop (64 * i)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have hne : P.drop (64 * i) ≠ [] := by
      intro e; have := congrArg List.length e; simp at this; omega
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, ← List.drop_drop, ih (by omega), enc_cons _ _ _ _ hne,
      List.drop_left' (xorBytes_len _ _ (by rw [blk_len]; simp) |>.trans (by simp; omega)), List.drop_drop]
    congr 1
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem rbD (m : Memory) (a : BitVec 64) (len j : Nat) (h : j < len) :
    (readBytes m a len).getD j 0 = m.read8 (a + BitVec.ofNat 64 j) := by
  rw [← List.getElem_eq_getD (h := by rw [len_rb]; exact h) 0]
  simp [readBytes]

theorem pk_byte (a b : BitVec 32) (c : Nat) (hc : c < 8) : (pk a b).extractLsb' (8 * c) 8 =
    if c < 4 then a.extractLsb' (8 * c) 8 else b.extractLsb' (8 * (c - 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold pk
  split
  · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    rw [if_pos (by omega)]
  · simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    rw [if_neg (by omega)]; congr 1; omega

/-- The bytes of a full block: what the stores do to the output, the input still to come and the
frame. -/
theorem blk_mem (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V : Vw} (h : Sh (E b) F lo out inp n key nonce P ctr i V) (hge : 64 ≤ n - 64 * i)
    (D : Nat → BitVec 64)
    (hD : ∀ j, j < 8 → D j = sw (ks key nonce (ctr + BitVec.ofNat 32 i)) j ^^^
      V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * i)) j)) :
    Wrote (Ar F lo out n) (E b).mem (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) ∧
    (∀ q, q < 12 → (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D).read64 (F + BitVec.ofNat 64 (64 + 8 * q))
      = sav (E b) q) ∧
    readBytes (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) out (64 * (i + 1))
      = (chacha20Encrypt key ctr nonce P).take (64 * (i + 1)) ∧
    readBytes (wblk V.m (out + BitVec.ofNat 64 (64 * i)) D) (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1))
      = P.drop (64 * (i + 1)) := by
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * i) := ⟨_, rfl⟩
  rw [← hO]
  have hlt := h.lt
  have hon := X.on
  have hin := X.inn
  obtain ⟨A, hA⟩ : ∃ A : BitVec 64 → Prop, A = fun x => ∃ c, c < 64 ∧ x = O + BitVec.ofNat 64 c := ⟨_, rfl⟩
  have Otn : ∀ c, c < 64 → (O + BitVec.ofNat 64 c).toNat = out.toNat + 64 * i + c := fun c hc => by
    rw [hO, Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
  have Ain : ∀ x, A x → InBuf (out, n) x := fun x hx => by
    rw [hA] at hx; obtain ⟨c, hc, rfl⟩ := hx
    show out.toNat ≤ _ ∧ _ < out.toNat + n
    rw [Otn c hc]; omega
  have WA : ∀ k, k ≤ 8 → Wrote A V.m (wpre V.m O D k) ∧ ∀ j, j < 8 → RwN (wpre V.m O D k) (adr O j) 8 := by
    intro k hk
    have base : ∀ j, j < 8 → RwN V.m (adr O j) 8 := fun j hj c hc => by
      rw [adr_eq _ _ hj, Cx.fadd_q809l]
      exact h.frm.w.isRw (X.rwo b _ (Ain _ (by rw [hA]; exact ⟨_, by omega, rfl⟩)))
    induction k with
    | zero => exact ⟨Wrote.refl_q809l _ _, base⟩
    | succ k ih =>
      have ih := ih (by omega)
      have w := ih.1.trans_q809l (Wrote.w64_q809l (D k) (fun c hc => by
        rw [adr_eq _ _ (by omega), Cx.fadd_q809l, hA]; exact ⟨_, by omega, rfl⟩) (ih.2 k (by omega)))
      exact ⟨w, fun j hj c hc => w.isRw (base j hj c hc)⟩
  have W8 := (WA 8 le_rfl).1
  refine ⟨h.frm.w.trans_q809l (W8.mono fun x hx => Or.inl (Ain x hx)), fun q hq => ?_, ?_, ?_⟩
  · show (wpre V.m O D 8).read64 _ = _
    rw [read64_congr_q809l (P := fun x => ¬ A x) (fun x hx => W8.rd x hx) _ ?_]
    · exact h.frm.sv q hq
    · intro c hc hx
      rw [Cx.fadd_q809l] at hx
      exact X.nso _ (Ain _ hx) (X.stk _ (by omega))
  · show readBytes (wpre V.m O D 8) _ _ = _
    rw [show 64 * (i + 1) = 64 * i + 64 by omega, rb_add, List.take_add, ← hO]
    congr 1
    · rw [← h.outm]
      unfold readBytes
      refine List.map_congr_left fun c hc => W8.rd _ ?_
      have hc := List.mem_range.mp hc
      rw [hA]; rintro ⟨c', hc', e⟩
      have := congrArg BitVec.toNat e
      rw [Otn c' hc', toNat_add_of_q809l _ _ (by omega)] at this; omega
    · have hQ : P.drop (64 * i) ≠ [] := by
        intro e; have := congrArg List.length e; simp [h.plen] at this; omega
      have hQl : 64 ≤ (P.drop (64 * i)).length := by simp [h.plen]; omega
      rw [enc_drop _ _ _ _ i (by rw [h.plen]; omega), enc_cons _ _ _ _ hQ,
        List.take_left' (xorBytes_len _ _ (by rw [blk_len]; simp) |>.trans (by rw [List.length_take]; omega))]
      apply List.ext_getElem
      · rw [len_rb, xorBytes_len _ _ (by rw [blk_len]; simp), List.length_take]; omega
      intro c h1 h2
      rw [len_rb] at h1
      simp only [readBytes, List.getElem_map, List.getElem_range, xorBytes, List.getElem_zipWith]
      rw [rd_wpre _ _ _ c h1 8 le_rfl, if_pos (by omega), hD _ (by omega), BitVec.extractLsb'_xor,
        ext_read64_q809l _ _ _ (by omega), adr_eq _ _ (by omega), Cx.fadd_q809l, Cx.fadd_q809l,
        show 64 * i + (8 * (c / 8) + c % 8) = 64 * i + c by omega]
      have hq : (List.drop (64 * i) P).getD c 0 = V.m.read8 (inp + BitVec.ofNat 64 (64 * i + c)) := by
        rw [← h.inm, rbD _ _ _ _ (by omega), Cx.fadd_q809l]
      have key8 : ∀ L : List (BitVec 32), (sw L (c / 8)).extractLsb' (8 * (c % 8)) 8 =
          (L.getD (c / 4) 0).extractLsb' (8 * (c % 4)) 8 := by
        intro L
        unfold sw
        rw [pk_byte _ _ _ (by omega)]
        split
        · rw [show 2 * (c / 8) = c / 4 by omega, show c % 8 = c % 4 by omega]
        · rw [show 2 * (c / 8) + 1 = c / 4 by omega, show c % 8 - 4 = c % 4 by omega]
      rw [List.getElem_take, List.getElem_eq_getD 0, hq, List.getElem_eq_getD 0, block_eq,
        ser_get _ c (by rw [List.length_zipWith, iter_len _ _ (initState_len _ _ _), initState_len]; omega),
        key8]
      exact BitVec.xor_comm _ _
  · show readBytes (wpre V.m O D 8) _ _ = _
    have e : readBytes (wpre V.m O D 8) (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1)) =
        readBytes V.m (inp + BitVec.ofNat 64 (64 * (i + 1))) (n - 64 * (i + 1)) := by
      unfold readBytes
      refine List.map_congr_left fun c hc => W8.rd _ ?_
      have hc := List.mem_range.mp hc
      rw [hA]; rintro ⟨c', hc', e⟩
      have t1 : (inp + BitVec.ofNat 64 (64 * (i + 1)) + BitVec.ofNat 64 c).toNat = inp.toNat + 64 * (i + 1) + c := by
        rw [Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
      rcases X.sod with hs | hd
      · have := congrArg BitVec.toNat e
        rw [t1, Otn c' hc'] at this
        simp only at hs; rw [hs] at this; omega
      · refine hd (O + BitVec.ofNat 64 c') ?_ ?_
        · exact Ain _ (by rw [hA]; exact ⟨c', hc', rfl⟩)
        · rw [← e]; show inp.toNat ≤ _ ∧ _ < inp.toNat + n
          rw [t1]; omega
    rw [e, show 64 * (i + 1) = 64 * i + 64 by omega, ← Cx.fadd_q809l, show n - (64 * i + 64) = (n - 64 * i) - 64 by omega]
    rw [← slice_rb _ _ (n - 64 * i) 64 _ (by omega), h.inm, List.drop_drop, List.take_of_length_le]
    simp [h.plen]; omega

theorem sw_ctr (K N : List (BitVec 8)) (c c' : BitVec 32) (q : Nat) (hq : q < 8) (h6 : q ≠ 6) :
    sw (initState K c N) q = sw (initState K c' N) q := by
  rw [initState_eq, initState_eq]
  obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | rfl


end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.Vec
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: 128-bit vector registers as four 32-bit lanes

`ln x j` is lane `j` of `x`, `P4 a b c d` the vector with lanes `a b c d`. The vector operations of
`ChaCha20_ctr32_neon` / `ChaCha20_512_neon` in lane form, and their `execInstPure` equations on the
`Vw`/`mk` view.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem toNat_P4 (a b c d : BitVec 32) :
    (P4 a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [P4, toNat_append']; omega

theorem toNat_ln (x : BitVec 128) (j : Nat) : (ln x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  simp [ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

@[simp] theorem ln_P4_0 (a b c d : BitVec 32) : ln (P4 a b c d) 0 = a := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_1 (a b c d : BitVec 32) : ln (P4 a b c d) 1 = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_2 (a b c d : BitVec 32) : ln (P4 a b c d) 2 = c := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_3 (a b c d : BitVec 32) : ln (P4 a b c d) 3 = d := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega

theorem P4_eta (x : BitVec 128) : P4 (ln x 0) (ln x 1) (ln x 2) (ln x 3) = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_P4, toNat_ln, toNat_ln, toNat_ln, toNat_ln]
  have := x.isLt
  norm_num; omega

theorem P4_ext {x y : BitVec 128} (h0 : ln x 0 = ln y 0) (h1 : ln x 1 = ln y 1) (h2 : ln x 2 = ln y 2)
    (h3 : ln x 3 = ln y 3) : x = y := by
  rw [← P4_eta x, ← P4_eta y, h0, h1, h2, h3]

/-! ## Lane extraction from the semantics' masks and shifts -/

theorem M32 : (4294967295#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 32 - 1) := rfl

theorem lnM (x : BitVec 128) (a : Nat) : x >>> (a * 32) &&& 4294967295#128 = ze (ln x a) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, ze, BitVec.toNat_setWidth, toNat_ln,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm a 32]
  have : x.toNat / 2 ^ (32 * a) % 2 ^ 32 < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt this]

theorem toNat_ze (a : BitVec 32) : (ze a).toNat = a.toNat := by
  simp only [ze, BitVec.toNat_setWidth]; have := a.isLt; omega

theorem ze_add (a b : BitVec 32) : ze a + ze b &&& 4294967295#128 = ze (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_add, toNat_ze, toNat_ze, toNat_ze,
    BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128), Nat.and_two_pow_sub_one_eq_mod]
  have := a.isLt; have := b.isLt
  omega

theorem ze_sub (a b : BitVec 32) : ze a - ze b &&& 4294967295#128 = ze (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [M32, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_sub, toNat_ze, toNat_ze, toNat_ze,
    BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - 1 < 2 ^ 128), Nat.and_two_pow_sub_one_eq_mod]
  have := a.isLt; have := b.isLt
  omega

theorem mbit (i : Nat) (hi : i < 128) : (4294967295#128).getLsbD i = decide (i < 32) := by
  rw [show (4294967295#128 : BitVec 128) = (BitVec.allOnes 32).zeroExtend 128 from rfl,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : i < 32 <;> simp [h, hi]

theorem ze_shr (a : BitVec 32) (k : Nat) : ze a >>> k &&& 4294967295#128 = ze (a >>> k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
    intro h2; by_contra h3; rw [BitVec.getLsbD_of_ge a _ (by omega)] at h2; exact absurd h2 (by simp)
  · simp [h]
    intro _; exact BitVec.getLsbD_of_ge a _ (by omega)

theorem ze_shl (a : BitVec 32) (k : Nat) : ze a <<< k &&& 4294967295#128 = ze (a <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft]
  by_cases h : i < 32
  · simp [h, hi, show i - k < 128 by omega]
  · simp [h]

theorem comb (a b c d : BitVec 32) :
    ze a ||| ze b <<< 32 ||| ze c <<< 64 ||| ze d <<< 96 = P4 a b c d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ze, P4, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append]
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128) by omega) with h | h | h | h
  · simp [hi, h, show i < 64 by omega, show i < 96 by omega]
  · simp [hi, show ¬ i < 32 by omega, show i < 64 by omega, show i < 96 by omega, show i - 32 < 128 by omega,
      BitVec.getLsbD_of_ge a i (by omega), show i - 32 < 32 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show i < 96 by omega, show i - 32 < 128 by omega,
      show i - 64 < 128 by omega, BitVec.getLsbD_of_ge a i (by omega), BitVec.getLsbD_of_ge b (i - 32) (by omega),
      show ¬ i - 32 < 32 by omega, show i - 64 < 32 by omega, show i - 32 - 32 = i - 64 by omega]
  · simp [hi, show ¬ i < 32 by omega, show ¬ i < 64 by omega, show ¬ i < 96 by omega, show i - 32 < 128 by omega,
      show i - 64 < 128 by omega, show i - 96 < 128 by omega, BitVec.getLsbD_of_ge a i (by omega),
      BitVec.getLsbD_of_ge b (i - 32) (by omega), BitVec.getLsbD_of_ge c (i - 64) (by omega),
      show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega, show i - 32 - 32 - 32 = i - 96 by omega]

/-- `SLI` on one lane: the shifted source over the destination's low `k` bits. -/
theorem ze_sli (u v : BitVec 32) (k : Nat) (hk : k < 32) :
    (ze u &&& ~~~((BitVec.allOnes (32 - k)).zeroExtend 128 <<< k) |||
      (ze v <<< k &&& 4294967295#128 &&& ((BitVec.allOnes (32 - k)).zeroExtend 128 <<< k))) &&& 4294967295#128
      = ze ((u &&& ~~~(BitVec.allOnes 32 <<< k)) ||| v <<< k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : (4294967295#128).getLsbD i = decide (i < 32) := mbit i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, m, ze, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  by_cases h : i < 32
  · by_cases h2 : i < k
    · simp [h, hi, h2]
    · simp [h, hi, h2, show i - k < 32 - k by omega, show i - k < 128 by omega, show i - k < 32 by omega]
  · simp [h]

/-! ## The lane-wise operations -/

theorem fold4 (F : Nat → BitVec 128) :
    List.foldl (fun b a => b ||| F a <<< (a * 32)) 0#128 (List.range' 0 4)
      = F 0 ||| F 1 <<< 32 ||| F 2 <<< 64 ||| F 3 <<< 96 := by
  simp [List.range', List.foldl]

/-! ## `execInstPure` in lane form -/

section
variable (E : State) (V : Vw) (pc : BitVec 64) (rm rn rd : BitVec 5)

theorem vx_add : execInstPure (.simdThreeSame true false 2#2 rm 0x10#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vadd (V.v rn) (V.v rm))) (pc + 4#64) := by
  simp [execInstPure, zipSimdLanes]
  rw [fold4 (fun a => (CpuState.readVReg128 (mk E V pc) rn >>> (a * 32) &&& 4294967295#128) +
    (CpuState.readVReg128 (mk E V pc) rm >>> (a * 32) &&& 4294967295#128) &&& 4294967295#128)]
  simp only [lnM, ze_add, comb]
  rfl

theorem vx_sub : execInstPure (.simdThreeSame true true 2#2 rm 0x10#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vsub (V.v rn) (V.v rm))) (pc + 4#64) := by
  simp [execInstPure, zipSimdLanes]
  rw [fold4 (fun a => (CpuState.readVReg128 (mk E V pc) rn >>> (a * 32) &&& 4294967295#128) -
    (CpuState.readVReg128 (mk E V pc) rm >>> (a * 32) &&& 4294967295#128) &&& 4294967295#128)]
  simp only [lnM, ze_sub, comb]
  rfl

theorem vx_eor : execInstPure (.simdThreeSame true true 0#2 rm 3#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (V.v rn ^^^ V.v rm)) (pc + 4#64) := by
  simp [execInstPure]; rfl

theorem vx_mov : execInstPure (.simdThreeSame true false 2#2 rn 3#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (V.v rn)) (pc + 4#64) := by
  simp [execInstPure]; rfl

theorem vx_shr (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x7#3, 25), (0x5#4, 0x0#3, 24), (0x5#4, 0x4#3, 20), (0x7#4, 0x6#3, 2)]) :
    execInstPure (.simdImmShift true true immh immb 0x00#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vshr (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [execInstPure, mapSimdLanes]
    rw [fold4]
    simp only [lnM, ze_shr, comb]
    rfl

theorem vx_shl (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x1#3, 1), (0x4#4, 0x2#3, 2)]) :
    execInstPure (.simdImmShift true false immh immb 0x0a#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vshl (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [execInstPure, mapSimdLanes]
    rw [fold4]
    simp only [lnM, ze_shl, comb]
    rfl

theorem vx_sli (immh : BitVec 4) (immb : BitVec 3) (k : Nat) (h : (immh, immb, k) ∈
    [(0x4#4, 0x7#3, 7), (0x5#4, 0x0#3, 8), (0x5#4, 0x4#3, 12)]) :
    execInstPure (.simdImmShift true true immh immb 0x0a#5 rn rd) (mk E V pc)
      = mk E (setVr V rd (vsli (V.v rd) (V.v rn) k)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473244287#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 7)).zeroExtend 128 <<< 7) by decide,
      show (4294967168#128 : BitVec 128) = (BitVec.allOnes (32 - 7)).zeroExtend 128 <<< 7 by decide, fold4]
    simp only [lnM, ze_sli _ _ 7 (by omega), comb]
    rfl
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473244415#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 8)).zeroExtend 128 <<< 8) by decide,
      show (4294967040#128 : BitVec 128) = (BitVec.allOnes (32 - 8)).zeroExtend 128 <<< 8 by decide, fold4]
    simp only [lnM, ze_sli _ _ 8 (by omega), comb]
    rfl
  · simp [execInstPure, zipSimdLanes]
    rw [show (340282366920938463463374607427473248255#128 : BitVec 128) =
      ~~~((BitVec.allOnes (32 - 12)).zeroExtend 128 <<< 12) by decide,
      show (4294963200#128 : BitVec 128) = (BitVec.allOnes (32 - 12)).zeroExtend 128 <<< 12 by decide, fold4]
    simp only [lnM, ze_sli _ _ 12 (by omega), comb]
    rfl

end

theorem rev16 (w : BitVec 32) :
    List.foldl (fun b a => b ||| (w >>> (a * 16) &&& 65535#32) <<< ((1 - a) * 16)) 0#32 (List.range' 0 2)
      = w.rotateLeft 16 := by
  simp only [List.range', List.foldl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : ∀ j, (65535#32).getLsbD j = decide (j < 16) := by
    intro j
    rw [show (65535#32 : BitVec 32) = (BitVec.allOnes 16).zeroExtend 32 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    by_cases h : j < 16 <;> simp [h]; omega
  rw [BitVec.getLsbD_rotateLeft]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero, Bool.false_or, m]
  by_cases h : i < 16
  · have e1 : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < (1 - 0) * 16) = true := by simp; omega
    have e3 : decide (i < (1 - 1) * 16) = false := by simp
    have e4 : decide (i - (1 - 1) * 16 < 16) = true := by simp; omega
    rw [e1, e2, e3, e4]
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      cond_true, cond_false, Bool.or_false, Bool.and_false]
    rfl
  · have e1 : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < (1 - 0) * 16) = false := by simp; omega
    have e3 : decide (i < (1 - 1) * 16) = false := by simp
    have e4 : decide (i - (1 - 1) * 16 < 16) = false := by simp; omega
    have e5 : decide (i - (1 - 0) * 16 < 16) = true := by simp; omega
    rw [e1, e2, e3, e4, e5]
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_or, Bool.not_false, Bool.and_true,
      cond_true, cond_false, Bool.or_false, Bool.and_false]
    congr 1; omega

theorem ext_bit (x : BitVec 128) (j i : Nat) (hj : j < 4) (hi : i < 128) :
    (BitVec.setWidth 128 ((x ++ x) >>> (32 * j))).getLsbD i = x.getLsbD ((32 * j + i) % 128) := by
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h : 32 * j + i < 128
  · simp [hi, h, Nat.mod_eq_of_lt h]
  · simp [hi, h]; congr 1; omega

theorem vext_bit (x : BitVec 128) (j i : Nat) (_hj : j < 4) (hi : i < 128) :
    (vext x j).getLsbD i = x.getLsbD ((32 * j + i) % 128) := by
  unfold vext P4 ln
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (show i < 32 ∨ (32 ≤ i ∧ i < 64) ∨ (64 ≤ i ∧ i < 96) ∨ (96 ≤ i ∧ i < 128) by omega) with h | h | h | h
  · rw [if_pos (by omega)]; simp [show i < 32 by omega]; congr 1; omega
  · rw [if_neg (by omega), if_pos (by omega)]; simp [show i - 32 < 32 by omega]; congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp [show i - 32 - 32 < 32 by omega]
    congr 1; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp [show i - 32 - 32 - 32 < 32 by omega]
    congr 1; omega

theorem ext_eq (x : BitVec 128) (j : Nat) (hj : j < 4) :
    BitVec.setWidth 128 ((x ++ x) >>> (32 * j)) = vext x j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ext_bit x j i hj hi, vext_bit x j i hj hi]

theorem ext1 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 32) = vext x 1 := ext_eq x 1 (by omega)
theorem ext2 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 64) = vext x 2 := ext_eq x 2 (by omega)
theorem ext3 (x : BitVec 128) : BitVec.setWidth 128 ((x ++ x) >>> 96) = vext x 3 := ext_eq x 3 (by omega)

section
variable (E : State) (V : Vw) (pc : BitVec 64) (rm rn rd : BitVec 5)

theorem vx_rev32 : execInstPure (.simdTwoRegMisc true true 1#2 0#5 rn rd) (mk E V pc)
    = mk E (setVr V rd (vrot (V.v rn) 16)) (pc + 4#64) := by
  simp [execInstPure]
  simp only [rev16]
  rfl

theorem vx_ext (imm : BitVec 4) (j : Nat) (h : (imm, j) ∈ [(4#4, 1), (8#4, 2), (0xc#4, 3)]) :
    execInstPure (.simdExt true rn imm rn rd) (mk E V pc) = mk E (setVr V rd (vext (V.v rn) j)) (pc + 4#64) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp [execInstPure]
    first
      | (rw [ext1]; rfl)
      | (rw [ext2]; rfl)
      | (rw [ext3]; rfl)
end

/-- `ushr t, #(32 - k)` then `sli t, #k`: a rotation. -/
theorem sli_rot (u : BitVec 32) (k : Nat) (h0 : 0 < k) (hk : k < 32) :
    sliL (u >>> (32 - k)) u k = u.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  unfold sliL
  rw [BitVec.getLsbD_rotateLeft]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight]
  by_cases h : i < k
  · have e : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < k % 32) = true := by simp; rw [Nat.mod_eq_of_lt hk]; omega
    simp only [e, e2, h, decide_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.or_false, cond_true]
    all_goals (try rw [Nat.mod_eq_of_lt hk])
  · have e : decide (i < 32) = true := by simp; omega
    have e2 : decide (i < k % 32) = false := by simp; rw [Nat.mod_eq_of_lt hk]; omega
    have e3 : decide (i - k < 32) = true := by simp; omega
    simp only [e, e2, e3, h, decide_false, Bool.not_true, Bool.and_false, Bool.true_and, Bool.not_false,
      Bool.and_true, Bool.false_and, Bool.false_or, cond_false]
    all_goals (try rw [Nat.mod_eq_of_lt hk])

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Mix
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: straight-line blocks mixing 32-bit scalar ALU and NEON lane instructions

`vop` reads a vector instruction as a `VOp`; `mf` is the effect of a mixed instruction on the
`Vw` view; `kmix` steps through a block of them.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem vexec (i : Instr) (o : VOp) (h : vop i = some o) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure i (mk E V pc) = mk E ⟨V.r, V.sp, V.ps, V.m, o.f V.v⟩ (pc + 4#64) := by
  cases i <;> simp only [vop, reduceCtorEq] at h
  case simdThreeSame q u size rm opc rn rd =>
    split_ifs at h with h1 h2 h3 h4 <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
      exact vx_add E V pc rm rn rd
    · simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h2
      exact vx_sub E V pc rm rn rd
    · simp only [Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h3
      exact vx_eor E V pc rm rn rd
    · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h4
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h4
      exact vx_mov E V pc rn rd
  case simdTwoRegMisc q u size opc rn rd =>
    split_ifs at h with h1 <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
    exact vx_rev32 E V pc rn rd
  case simdImmShift q u immh immb opc rn rd =>
    split_ifs at h with h1 h2 h3 <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    · obtain ⟨kk, hk, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      refine vx_shr E V pc rn rd immh immb kk ?_
      unfold shrAmt at hk
      split_ifs at hk with a b c d <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk
      all_goals simp_all [Bool.and_eq_true, beq_iff_eq]
    · obtain ⟨kk, hk, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      refine vx_sli E V pc rn rd immh immb kk ?_
      unfold sliAmt at hk
      split_ifs at hk with a b c <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk
      all_goals simp_all [Bool.and_eq_true, beq_iff_eq]
    · obtain ⟨kk, hk, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h3
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h3
      refine vx_shl E V pc rn rd immh immb kk ?_
      unfold shlAmt at hk
      split_ifs at hk with a b <;> simp only [Option.some.injEq, reduceCtorEq] at hk <;> subst hk
      all_goals simp_all [Bool.and_eq_true, beq_iff_eq]
  case simdExt q rn imm rm rd =>
    split_ifs at h with h1 <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨j, hj, rfl⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    refine vx_ext E V pc rn rd imm j ?_
    unfold extAmt at hj
    split_ifs at hj with a b c <;> simp only [Option.some.injEq, reduceCtorEq] at hj <;> subst hj
    all_goals simp_all

/-! ## Mixed instructions -/

theorem baseNil_ok (i : Instr) (h : baseNil i = true) : ∀ s s' : State, instEffectsBase s s' i = [] := by
  intro s s'
  cases i <;> simp_all [baseNil, instEffectsBase]

theorem baseNil_sys (i : Instr) (h : baseNil i = true) : i ≠ .system false 0#16 := by
  rintro rfl; simp [baseNil] at h

theorem mexec (i : Instr) (h : mok i = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure i (mk E V pc) = mk E (mf i V) (pc + 4#64) := by
  unfold mf
  split
  · rename_i o ho; exact vexec i o ho E V pc
  · rename_i ho
    have hw : wok i = true := by simp [mok, ho] at h; exact h.1.1
    rw [if_pos hw, wexec i hw]
    rfl

theorem mf_sp (i : Instr) (V : Vw) : (mf i V).sp = V.sp ∧ (mf i V).m = V.m ∧ (mf i V).ps = V.ps := by
  unfold mf
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem foldl_mf_sp (l : List Instr) (V : Vw) :
    (l.foldl (fun V i => mf i V) V).sp = V.sp ∧ (l.foldl (fun V i => mf i V) V).m = V.m ∧
      (l.foldl (fun V i => mf i V) V).ps = V.ps := by
  induction l generalizing V with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons i l ih =>
    simp only [List.foldl_cons]
    obtain ⟨a, b, c⟩ := ih (mf i V)
    obtain ⟨a', b', c'⟩ := mf_sp i V
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

theorem foldl_mf_v (l : List Instr) (V : Vw) :
    (l.foldl (fun V i => mf i V) V).v = vrun (l.filterMap vop) V.v := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, ih]
    unfold mf
    split
    · rename_i o ho; simp [List.filterMap_cons, ho, vrun]
    · rename_i ho
      simp only [List.filterMap_cons, ho]
      split <;> rfl

theorem foldl_mf_r (l : List Instr) (V : Vw) :
    (l.foldl (fun V i => mf i V) V).r = (sfilt l).foldl rstep V.r := by
  induction l generalizing V with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, ih, sfilt]
    unfold mf
    split
    · rename_i o ho; simp [List.filter_cons, ho]
    · rename_i ho
      by_cases hw : wok i = true
      · simp only [if_pos hw, List.filter_cons, ho, hw, Option.isNone_none, Bool.and_self, if_true,
          List.foldl_cons]
        rfl
      · simp only [if_neg hw, List.filter_cons, ho, Option.isNone_none, Bool.true_and, hw,
          Bool.false_eq_true, if_false]

theorem alu_upd (i : Instr) (hw : wok i = true) (f : BitVec 5 → BitVec 32) :
    alu i f = upd f (wd i) (alu i f (wd i)) := by
  funext j
  rcases wok_inv i hw with ⟨d, n, m, rfl, -⟩ | ⟨d, n, m, rfl, -⟩ | ⟨d, n, lsb, rfl, -⟩ |
    ⟨d, imm, hh, rfl, -⟩ | ⟨d, imm, hh, rfl, -⟩ <;>
  · simp only [alu, wd, upd]; split <;> simp_all

theorem rstep_view (l : List Instr) (hw : l.all wok = true) (r : BitVec 5 → BitVec 64) :
    (fun j => lo32 (l.foldl rstep r j)) = l.foldl (fun f i => alu i f) (fun j => lo32 (r j)) := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hw
    simp only [List.foldl_cons]
    rw [ih hw.2]
    congr 1
    rw [alu_upd i hw.1]
    funext j
    simp only [rstep, upd, Poly.set]
    split
    · exact lo32_zx_q809l _
    · rfl

theorem rstep_other (l : List Instr) (r : BitVec 5 → BitVec 64) (j : BitVec 5)
    (hj : ∀ i ∈ l, wd i ≠ j) : l.foldl rstep r j = r j := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun i' h' => hj i' (List.mem_cons_of_mem _ h'))]
    simp only [rstep, Poly.set]
    rw [if_neg (fun e => hj i List.mem_cons_self e.symm)]

theorem rstep_zx (l : List Instr) (r : BitVec 5 → BitVec 64) (j : BitVec 5)
    (hj : ∃ i ∈ l, wd i = j) : l.foldl rstep r j = zx (lo32 (l.foldl rstep r j)) := by
  induction l generalizing r with
  | nil => simp at hj
  | cons i l ih =>
    simp only [List.foldl_cons]
    by_cases h : ∃ i' ∈ l, wd i' = j
    · exact ih _ h
    · have hi : wd i = j := by
        obtain ⟨i', hi', e⟩ := hj
        rcases List.mem_cons.mp hi' with rfl | h'
        · exact e
        · exact absurd ⟨i', h', e⟩ h
      rw [rstep_other l _ j (fun i' hi' e => h ⟨i', hi', e⟩)]
      simp only [rstep, Poly.set, if_pos hi.symm, lo32_zx_q809l]

/-! ## Stepping through a mixed block -/

theorem mcov (i : Instr) (h : mok i = true) :
    isDitCovered i = true ∧ (∀ s s' : State, instEffectsBase s s' i = []) ∧ i ≠ .system false 0#16 := by
  simp only [mok, Bool.and_eq_true] at h
  exact ⟨h.1.2, baseNil_ok i h.2, baseNil_sys i h.2⟩

theorem kmix {E : Bool → State} (hR : Run E s₀) (l : List Instr) (hok : l.all mok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some l[n])
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V i => mf i V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := mcov i hok.1
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := fun W => mf_sp i W
    refine kpure_q809l hR (fun b => mf i (V b)) pcv (pcv + 4#64) o i (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => mexec i hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
      (fun b hb => by rw [(hs (V b)).1]; exact hb)
    refine ih hok.2 (o + 4) (pcv + 4#64) (fun n hn => ?_) ?_ (by simp at ho; omega) (by omega)
      (fun b => by rw [(hs (V b)).2.1]; exact hc b) (fun b n hn => ?_) ?_
    · have := hdec (n + 1) (by simpa using hn)
      rw [show o + 4 + 4 * n = o + 4 * (n + 1) from by omega]
      simpa using this
    · rw [ha, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add,
        Nat.add_assoc]
    · have := hra b (n + 1) (by simpa using hn)
      rwa [show pcv + BitVec.ofNat 64 (4 * (n + 1)) = pcv + 4#64 + BitVec.ofNat 64 (4 * n) from by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this
    · have e : pcv + 4#64 + BitVec.ofNat 64 (4 * l.length)
          = pcv + BitVec.ofNat 64 (4 * (i :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

/-- The view after a mixed block. -/
theorem foldl_mf (l : List Instr) (V : Vw) :
    l.foldl (fun V i => mf i V) V = ⟨(sfilt l).foldl rstep V.r, V.sp, V.ps, V.m, vrun (l.filterMap vop) V.v⟩ := by
  obtain ⟨a, b, c⟩ := foldl_mf_sp l V
  rw [← foldl_mf_r, ← foldl_mf_v, ← a, ← b, ← c]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Thread
/-!
# q794n: one NEON thread of four row vectors computes ChaCha double rounds

A thread holds the rows `A B C D` of a ChaCha state (lane `j` of row `r` is word `4 r + j`) and a
scratch register `T`. `half` is the column (or diagonal) round on all four lanes at once; the `ext`s
between rotate the rows so that the second `half` works on the diagonals.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

/-! ## Lanes of the vector operations -/

theorem four (j : Nat) (hj : j < 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem ln_vadd (x y : BitVec 128) (j : Nat) (hj : j < 4) : ln (vadd x y) j = ln x j + ln y j := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vadd]

theorem ln_xor (x y : BitVec 128) (j : Nat) : ln (x ^^^ y) j = ln x j ^^^ ln y j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [ln, BitVec.getLsbD_extractLsb', hi]

theorem ln_vrot (x : BitVec 128) (k j : Nat) (hj : j < 4) : ln (vrot x k) j = (ln x j).rotateLeft k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vrot]

theorem ln_vshr (x : BitVec 128) (k j : Nat) (hj : j < 4) : ln (vshr x k) j = ln x j >>> k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vshr]

theorem ln_vsli (x y : BitVec 128) (k j : Nat) (hj : j < 4) :
    ln (vsli x y k) j = sliL (ln x j) (ln y j) k := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vsli]

theorem ln_vext (x : BitVec 128) (s j : Nat) (hj : j < 4) : ln (vext x s) j = ln x ((s + j) % 4) := by
  rcases four j hj with rfl | rfl | rfl | rfl <;> simp [vext]

theorem sli12 (u : BitVec 32) : sliL (u >>> 20) u 12 = u.rotateLeft 12 := sli_rot u 12 (by omega) (by omega)
theorem sli8 (u : BitVec 32) : sliL (u >>> 24) u 8 = u.rotateLeft 8 := sli_rot u 8 (by omega) (by omega)
theorem sli7 (u : BitVec 32) : sliL (u >>> 25) u 7 = u.rotateLeft 7 := sli_rot u 7 (by omega) (by omega)

/-! ## The thread template -/

section
variable {a b c d t : BitVec 5} (h : Dist a b c d t) (v : BitVec 5 → BitVec 128)
include h

theorem half_a : vrun (half a b c d t) v a = qA (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qA, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

theorem half_b : vrun (half a b c d t) v b = qB (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qB, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

theorem half_c : vrun (half a b c d t) v c = qC (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qC, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

theorem half_d : vrun (half a b c d t) v d = qD (v a) (v b) (v c) (v d) := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  apply P4_ext <;>
  simp [vrun, half, VOp.f, vupd, Ne.symm, *, qD, qrl, quarterRound, ln_vadd, ln_xor, ln_vrot, ln_vshr,
    ln_vsli, sli12, sli8, sli7]

end

theorem vrun_append (l₁ l₂ : List VOp) (v : BitVec 5 → BitVec 128) :
    vrun (l₁ ++ l₂) v = vrun l₂ (vrun l₁ v) := by
  simp [vrun, List.foldl_append]

theorem vrun_other (l : List VOp) (v : BitVec 5 → BitVec 128) (j : BitVec 5) (hj : ∀ o ∈ l, o.d ≠ j) :
    vrun l v j = v j := by
  induction l generalizing v with
  | nil => rfl
  | cons o l ih =>
    simp only [vrun, List.foldl_cons] at ih ⊢
    rw [ih _ (fun o' h' => hj o' (List.mem_cons_of_mem _ h'))]
    have := hj o List.mem_cons_self
    cases o <;> simp only [VOp.f, vupd, VOp.d] at this ⊢ <;> rw [if_neg (Ne.symm this)]

theorem qround_eq (st : List (BitVec 32)) (x y z w : Nat) : qround st x y z w =
    (((st.set x (quarterRound st[x]! st[y]! st[z]! st[w]!).1).set y
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.1).set z
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.2.1).set w
      (quarterRound st[x]! st[y]! st[z]! st[w]!).2.2.2 := rfl

theorem dr_rows (A B C D : BitVec 128) :
    rows (drA A B C D) (drB A B C D) (drC A B C D) (drD A B C D) = innerBlock (rows A B C D) := by
  simp only [rows, drA, drB, drC, drD, innerBlock, qround_eq]
  simp [qA, qB, qC, qD, qrl, ln_vext]

section
variable {a b c d t : BitVec 5} (h : Dist a b c d t)
include h

theorem exts_eval (x y z : Nat) (w : BitVec 5 → BitVec 128) :
    vrun [.ext c c x, .ext d d y, .ext b b z] w a = w a ∧
    vrun [.ext c c x, .ext d d y, .ext b b z] w b = vext (w b) z ∧
    vrun [.ext c c x, .ext d d y, .ext b b z] w c = vext (w c) x ∧
    vrun [.ext c c x, .ext d d y, .ext b b z] w d = vext (w d) y := by
  have := h.ab; have := h.ac; have := h.ad; have := h.a_t; have := h.bc; have := h.bd; have := h.bt
  have := h.cd; have := h.ct; have := h.dt
  simp [vrun, VOp.f, vupd, Ne.symm, *]

theorem dround_eval (v : BitVec 5 → BitVec 128) :
    vrun (dround a b c d t) v a = drA (v a) (v b) (v c) (v d) ∧
    vrun (dround a b c d t) v b = drB (v a) (v b) (v c) (v d) ∧
    vrun (dround a b c d t) v c = drC (v a) (v b) (v c) (v d) ∧
    vrun (dround a b c d t) v d = drD (v a) (v b) (v c) (v d) := by
  simp only [dround, vrun_append]
  obtain ⟨e1, e2, e3, e4⟩ := exts_eval h 2 1 3 (vrun (half a b c d t)
    (vrun [.ext c c 2, .ext d d 3, .ext b b 1] (vrun (half a b c d t) v)))
  obtain ⟨f1, f2, f3, f4⟩ := exts_eval h 2 3 1 (vrun (half a b c d t) v)
  rw [e1, e2, e3, e4, half_a h, half_b h, half_c h, half_d h, f1, f2, f3, f4, half_a h, half_b h,
    half_c h, half_d h]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## Projecting a block onto the registers of one thread -/

theorem VOp.f_ne (o : VOp) (v : BitVec 5 → BitVec 128) (j : BitVec 5) (hj : j ≠ o.d) : o.f v j = v j := by
  cases o <;> simp only [VOp.f, VOp.d, vupd] at hj ⊢ <;> rw [if_neg hj]

theorem VOp.f_dep (o : VOp) (v w : BitVec 5 → BitVec 128) (hs : ∀ s ∈ o.src, v s = w s) :
    o.f v o.d = o.f w o.d := by
  cases o <;> simp_all [VOp.f, VOp.d, VOp.src, vupd]

theorem vrun_proj (l : List VOp) (R : List (BitVec 5))
    (hcl : ∀ o ∈ l, o.d ∈ R → ∀ s ∈ o.src, s ∈ R) (f g : BitVec 5 → BitVec 128)
    (hfg : ∀ j ∈ R, f j = g j) :
    ∀ j ∈ R, vrun l f j = vrun (l.filter (fun o => decide (o.d ∈ R))) g j := by
  induction l generalizing f g with
  | nil => exact hfg
  | cons o l ih =>
    have hcl' := fun o' h' => hcl o' (List.mem_cons_of_mem _ h')
    by_cases hd : o.d ∈ R
    · rw [List.filter_cons_of_pos (by simpa using hd)]
      simp only [vrun, List.foldl_cons]
      refine ih hcl' _ _ (fun j hj => ?_)
      by_cases e : j = o.d
      · subst e
        exact VOp.f_dep o f g (fun s hs => hfg s (hcl o List.mem_cons_self hd s hs))
      · rw [VOp.f_ne o f j e, VOp.f_ne o g j e]; exact hfg j hj
    · rw [List.filter_cons_of_neg (by simpa using hd)]
      simp only [vrun, List.foldl_cons]
      refine ih hcl' _ _ (fun j hj => ?_)
      rw [VOp.f_ne o f j (fun e => hd (e ▸ hj))]; exact hfg j hj

/-- Projection, in the form used: the block restricted to `R` is `t`. -/
theorem vrun_proj' (l : List VOp) (R : List (BitVec 5))
    (hcl : (l.all fun o => !(decide (o.d ∈ R)) || o.src.all (fun s => decide (s ∈ R))) = true)
    (t : List VOp) (ht : l.filter (fun o => decide (o.d ∈ R)) = t) (f : BitVec 5 → BitVec 128) :
    ∀ j ∈ R, vrun l f j = vrun t f j := by
  rw [← ht]
  refine vrun_proj l R (fun o ho hd s hs => ?_) f f (fun _ _ => rfl)
  have := List.all_eq_true.mp hcl o ho
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true,
    decide_eq_true_eq] at this
  rcases this with h1 | h1
  · exact absurd hd h1
  · exact h1 s hs

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Body512
/-!
# q794n: the 512-byte loop body (`0x1009b50 .. 0x100a1ac`, again at `0x100a2a8 .. 0x100a904`):
two scalar and six NEON double rounds
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q794N

theorem body512_len : body512.length = 408 := by decide

theorem body512_dec1 : ∀ n (hn : n < body512.length), decode (word (0x8b50 + 4 * n)) = some body512[n] :=
  dec_of (by decide +kernel)

theorem body512_dec2 : ∀ n (hn : n < body512.length), decode (word (0x92a8 + 4 * n)) = some body512[n] :=
  dec_of (by decide +kernel)

theorem body512_mok : body512.all mok = true := by decide +kernel

theorem body512_s : sfilt body512 = nbody ++ nbody := by decide +kernel

theorem body512_t (a : Nat) (ha : a ∈ [0, 4, 8, 12, 16, 20]) :
    (body512.filterMap vop).filter (fun o => decide (o.d ∈ T5 a)) =
      dround (BitVec.ofNat 5 a) (BitVec.ofNat 5 (a + 1)) (BitVec.ofNat 5 (a + 2)) (BitVec.ofNat 5 (a + 3))
        (BitVec.ofNat 5 (24 + a / 4)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem body512_c (a : Nat) (ha : a ∈ [0, 4, 8, 12, 16, 20]) :
    ((body512.filterMap vop).all fun o => !(decide (o.d ∈ T5 a)) || o.src.all (fun s => decide (s ∈ T5 a))) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem body512_vd : ((body512.filterMap vop).all fun o => decide (o.d ∈ R5)) = true := by
  decide +kernel

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Round256
/-!
# q794n: the ten double rounds of the 256-byte loop (`0x1009438 .. 0x100976c`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem nv_rstep (r : BitVec 5 → BitVec 64) : nv (nbody.foldl rstep r) = innerBlock (nv r) := by
  unfold nv
  rw [rstep_view nbody nbody_wok r, nbody_eq]

theorem th_step (v : BitVec 5 → BitVec 128) (R : List (BitVec 5)) (a : Nat) (t : BitVec 5)
    (hR : R = [BitVec.ofNat 5 a, BitVec.ofNat 5 (a + 1), BitVec.ofNat 5 (a + 2), BitVec.ofNat 5 (a + 3), t])
    (hD : Dist (BitVec.ofNat 5 a) (BitVec.ofNat 5 (a + 1)) (BitVec.ofNat 5 (a + 2)) (BitVec.ofNat 5 (a + 3)) t)
    (l : List VOp)
    (hcl : (l.all fun o => !(decide (o.d ∈ R)) || o.src.all (fun s => decide (s ∈ R))) = true)
    (ht : l.filter (fun o => decide (o.d ∈ R)) = dround (BitVec.ofNat 5 a) (BitVec.ofNat 5 (a + 1))
      (BitVec.ofNat 5 (a + 2)) (BitVec.ofNat 5 (a + 3)) t) :
    th (vrun l v) a = innerBlock (th v a) := by
  have P := vrun_proj' l R hcl _ ht v
  obtain ⟨e1, e2, e3, e4⟩ := dround_eval hD v
  unfold th
  rw [P _ (by rw [hR]; simp), P _ (by rw [hR]; simp), P _ (by rw [hR]; simp), P _ (by rw [hR]; simp),
    e1, e2, e3, e4, dr_rows]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Head256
/-!
# q794n: the 256-byte loop from its head `0x10093c0` to the branch `0x10097e0`

The setup of the scalar block and the three NEON blocks, the ten double rounds, the final additions.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem rows_vadd (A B C D A' B' C' D' : BitVec 128) :
    rows (vadd A A') (vadd B B') (vadd C C') (vadd D D') = List.zipWith (· + ·) (rows A B C D) (rows A' B' C' D') := by
  simp [rows, ln_vadd]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Out
/-!
# q794n: the bytes of a NEON block (`st1` of four keystream-xor-input vectors) as a `wblk`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem st4_wblk (v : BitVec 5 → BitVec 128) (vt : BitVec 5) (O : BitVec 64) (m : Memory) :
    simdStoreRegs .Q128 v 4 vt O m =
      wblk m O (dv (v vt) (v (vt + 1#5)) (v (vt + 1#5 + 1#5)) (v (vt + 1#5 + 1#5 + 1#5))) := by
  simp only [simdStoreRegs, Mem.writeSimdSized, Mem.write128, wblk, dv, adr, SimdMemSize.bytes]
  rw [Cx.fadd_q809l 16 16, Cx.fadd_q809l 32 16]

theorem lo_xor (x y : BitVec 128) : (x ^^^ y).extractLsb' 0 64 = x.extractLsb' 0 64 ^^^ y.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem hi_xor (x y : BitVec 128) : (x ^^^ y).extractLsb' 64 64 = x.extractLsb' 64 64 ^^^ y.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem lo_rd128 (m : Memory) (a : BitVec 64) : (m.read128 a).extractLsb' 0 64 = m.read64 a := by
  unfold Mem.read128
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, toNat_append']
  have := (m.read64 a).isLt; have := (m.read64 (a + 8#64)).isLt
  simp only [Nat.shiftRight_zero]; omega

theorem hi_rd128 (m : Memory) (a : BitVec 64) : (m.read128 a).extractLsb' 64 64 = m.read64 (a + 8#64) := by
  unfold Mem.read128
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, toNat_append', Nat.shiftRight_eq_div_pow]
  have := (m.read64 a).isLt; have := (m.read64 (a + 8#64)).isLt
  omega

theorem lo_ln (x : BitVec 128) : x.extractLsb' 0 64 = pk (ln x 0) (ln x 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, toNat_ln, toNat_ln, BitVec.extractLsb'_toNat]
  have := x.isLt
  simp only [Nat.shiftRight_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one]; omega

theorem hi_ln (x : BitVec 128) : x.extractLsb' 64 64 = pk (ln x 2) (ln x 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pk, toNat_ln, toNat_ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  norm_num
  omega

theorem rows_getD (A B C D : BitVec 128) :
    (rows A B C D).getD 0 0 = ln A 0 ∧ (rows A B C D).getD 1 0 = ln A 1 ∧ (rows A B C D).getD 2 0 = ln A 2 ∧
    (rows A B C D).getD 3 0 = ln A 3 ∧ (rows A B C D).getD 4 0 = ln B 0 ∧ (rows A B C D).getD 5 0 = ln B 1 ∧
    (rows A B C D).getD 6 0 = ln B 2 ∧ (rows A B C D).getD 7 0 = ln B 3 ∧ (rows A B C D).getD 8 0 = ln C 0 ∧
    (rows A B C D).getD 9 0 = ln C 1 ∧ (rows A B C D).getD 10 0 = ln C 2 ∧ (rows A B C D).getD 11 0 = ln C 3 ∧
    (rows A B C D).getD 12 0 = ln D 0 ∧ (rows A B C D).getD 13 0 = ln D 1 ∧ (rows A B C D).getD 14 0 = ln D 2 ∧
    (rows A B C D).getD 15 0 = ln D 3 := by
  simp [rows]

/-- The doublewords of the four vectors whose words are `W`. -/
theorem dv_rows (A B C D : BitVec 128) (W : List (BitVec 32)) (h : rows A B C D = W) (j : Nat) (hj : j < 8) :
    dv A B C D j = sw W j := by
  subst h
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩ := rows_getD A B C D
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | simp only [dv, sw, lo_ln, hi_ln, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

theorem dv_xor (A B C D A' B' C' D' : BitVec 128) (j : Nat) :
    dv (A ^^^ A') (B ^^^ B') (C ^^^ C') (D ^^^ D') j = dv A B C D j ^^^ dv A' B' C' D' j := by
  obtain _|_|_|_|_|_|_|_|j := j <;> simp only [dv, lo_xor, hi_xor]

/-- The input doublewords as `ld1` reads them. -/
theorem dv_rd (m : Memory) (I : BitVec 64) (j : Nat) (hj : j < 8) :
    dv (m.read128 I) (m.read128 (I + BitVec.ofNat 64 16)) (m.read128 (I + BitVec.ofNat 64 16 + BitVec.ofNat 64 16))
      (m.read128 (I + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) j = m.read64 (adr I j) := by
  rw [Cx.fadd_q809l 16 16, Cx.fadd_q809l 32 16]
  obtain _|_|_|_|_|_|_|_|j := j
  all_goals first
    | omega
    | simp only [dv, adr, lo_rd128, hi_rd128]

/-! ## Input bytes read before earlier output bytes are written -/

theorem read64_congr {m m' : Memory} {a a' : BitVec 64}
    (h : ∀ t, t < 8 → m.read8 (a + BitVec.ofNat 64 t) = m'.read8 (a' + BitVec.ofNat 64 t)) :
    m.read64 a = m'.read64 a' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e1 := ext_read64_q809l m a (i / 8) (by omega)
  have e2 := ext_read64_q809l m' a' (i / 8) (by omega)
  rw [h _ (by omega)] at e1
  have := congrArg (fun x => x.getLsbD (i % 8)) (e1.trans e2.symm)
  simp only [BitVec.getLsbD_extractLsb'] at this
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  simpa [show i % 8 < 8 by omega] using this

theorem getD_drop' (P : List (BitVec 8)) (a x : Nat) : (P.drop a).getD x 0 = P.getD (a + x) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Two memories holding the same input bytes from `inp + 64 j` and `inp + 64 j'`. -/
theorem inm_read64 {m m' : Memory} {inp : BitVec 64} {n j j' : Nat} {P : List (BitVec 8)}
    (h : readBytes m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) = P.drop (64 * j))
    (h' : readBytes m' (inp + BitVec.ofNat 64 (64 * j')) (n - 64 * j') = P.drop (64 * j'))
    (hj : j ≤ j') (q : Nat) (hq : q < 8) (hn : 64 * j' + 64 ≤ n) :
    m.read64 (adr (inp + BitVec.ofNat 64 (64 * j')) q) = m'.read64 (adr (inp + BitVec.ofNat 64 (64 * j')) q) := by
  rw [adr_eq _ _ hq]
  refine read64_congr fun t ht => ?_
  have a1 := rbD m (inp + BitVec.ofNat 64 (64 * j)) (n - 64 * j) (64 * (j' - j) + 8 * q + t) (by omega)
  have a2 := rbD m' (inp + BitVec.ofNat 64 (64 * j')) (n - 64 * j') (8 * q + t) (by omega)
  rw [h, getD_drop'] at a1
  rw [h', getD_drop'] at a2
  have e1 : inp + BitVec.ofNat 64 (64 * j') + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 t
      = inp + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 (64 * (j' - j) + 8 * q + t) := by
    rw [Cx.fadd_q809l, Cx.fadd_q809l, Cx.fadd_q809l]; congr 2; omega
  have e2 : inp + BitVec.ofNat 64 (64 * j') + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 t
      = inp + BitVec.ofNat 64 (64 * j') + BitVec.ofNat 64 (8 * q + t) := by
    simp only [Cx.fadd_q809l, Nat.add_assoc]
  rw [e1, ← a1, e1.symm.trans e2, ← a2]
  congr 1; omega

end Q794N
end

section
-- module Solutions.Q809L.Q794N.VMem
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `ld1`/`st1` (multiple structures, `.4s`/`.16b`, 128-bit registers) on the `Vw` view
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem loadRegs_mk (m : Memory) (k : Nat) : ∀ (vt : BitVec 5) (ea : BitVec 64) (E : State) (V : Vw)
    (pc : BitVec 64), simdLoadRegs .Q128 m k vt ea (mk E V pc) = mk E ⟨V.r, V.sp, V.ps, V.m, ldv m k vt ea V.v⟩ pc := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro vt ea E V pc
    show simdLoadRegs .Q128 m k (vt + 1#5) (ea + BitVec.ofNat 64 16) ((mk E V pc).writeVReg128 vt (m.read128 ea)) = _
    exact ih (vt + 1#5) (ea + BitVec.ofNat 64 16) E ⟨V.r, V.sp, V.ps, V.m, vupd V.v vt (m.read128 ea)⟩ pc

/-- `ld1 {vt..}, [xn]` / `ld1 {vt..}, [xn], #16k`. -/
theorem kld1 {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt : BitVec 5) (post : Bool) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi true true size nr (.gpr n) post 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, (V b).m.canRead ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨if post then Poly.set (V b).r n (ea + BitVec.ofNat 64 (nr * 16)) else (V b).r,
      (V b).sp, (V b).ps, (V b).m, ldv (V b).m nr vt ea (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memRead ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [loadRegs_mk]
    cases post
    · simp only [Bool.false_eq_true, if_false]; subst hpc; rfl
    · simp only [if_true, beq_self_eq_true, CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
      subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    rfl

/-- `st1 {vt..}, [xn]` / `st1 {vt..}, [xn], #16k`. -/
theorem kst1 {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt : BitVec 5) (post : Bool) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi false true size nr (.gpr n) post 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hw : ∀ b, (V b).m.canWrite ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨if post then Poly.set (V b).r n (ea + BitVec.ofNat 64 (nr * 16)) else (V b).r,
      (V b).sp, (V b).ps, simdStoreRegs .Q128 (V b).v nr vt ea (V b).m, (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memWrite ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hw b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    cases post
    · simp only [Bool.false_eq_true, if_false]; subst hpc; rfl
    · simp only [if_true, beq_self_eq_true, CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
      subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hw b]
    rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullA
/-!
# q794n: the 256-byte output, part A (`0x10097e0 .. 0x1009848`)

The branch on the bytes left, the scalar block's keystream xor input (into `kra`), and the first
NEON block's keystream xor input (into `v0..v3`).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

theorem addz (x : BitVec 64) (a : Nat) (c : BitVec 12) :
    x + BitVec.ofNat 64 a + c.zeroExtend 64 = x + BitVec.ofNat 64 (a + c.toNat) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := c.isLt
  rw [Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 64)]; omega

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- Input bytes are readable. -/
theorem rdIn (X : Cx E F lo out inp n) (b : Bool) {m : Memory} (w : Wrote (Ar F lo out n) (E b).mem m)
    (a len : Nat) (h : a + len ≤ n) : m.canRead (inp + BitVec.ofNat 64 a) len = true := by
  refine canRead_of len _ (fun c hc => ?_)
  rw [Cx.fadd_q809l]
  refine readable_congr (w.perm _) (w.vm _) (X.rdi b _ ?_)
  show inp.toNat ≤ _ ∧ _ < inp.toNat + n
  rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega

/-- Output bytes are writable. -/
theorem rwOut (X : Cx E F lo out inp n) (b : Bool) {m : Memory} (w : Wrote (Ar F lo out n) (E b).mem m)
    (a len : Nat) (h : a + len ≤ n) : RwN m (out + BitVec.ofNat 64 a) len := by
  intro c hc
  rw [Cx.fadd_q809l]
  refine w.isRw (X.rwo b _ ?_)
  show out.toNat ≤ _ ∧ _ < out.toNat + n
  rw [toNat_add_of_q809l _ _ (by have := X.on; omega)]; omega

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FullC
/-!
# q794n: the 256-byte output, part C (`0x1009874 .. 0x10098a4`) and the loop branch

The three NEON blocks' stores (the third block's input loaded after the first two blocks'
outputs), then `b.hi` back to the loop head or on to the epilogue.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem rows_add4 {A B C D : BitVec 128} {K N : List (BitVec 8)} {c : BitVec 32}
    (h : rows A B C D = initState K c N) :
    rows A B C (vadd D (P4 4#32 0#32 0#32 0#32)) = initState K (c + 4#32) N := by
  rw [initState_eq] at h ⊢
  simp only [rows, List.cons.injEq] at h ⊢
  rw [ln_vadd _ _ 0 (by omega), ln_vadd _ _ 1 (by omega), ln_vadd _ _ 2 (by omega), ln_vadd _ _ 3 (by omega)]
  simp only [ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3, BitVec.add_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by rw [h12], h13, h14, h15, trivial⟩

theorem wblk_congr (m : Memory) (O : BitVec 64) {D D' : Nat → BitVec 64} (h : ∀ q, q < 8 → D q = D' q) :
    wblk m O D = wblk m O D' := by
  unfold wblk
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    h 6 (by omega), h 7 (by omega)]

/-- `st1 {vt..vt+3}, [xn], #64`, the memory named. -/
theorem kst1m {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (n vt : BitVec 5) (ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.simdLdSt1Multi false true 0#2 4 (.gpr n) true 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hw : ∀ b, (V b).m.canWrite ea 64 = true)
    (hm : ∀ b, simdStoreRegs .Q128 (V b).v 4 vt ea (V b).m = m' b)
    (h : Reach k s₀ (fun b => mk (E b) ⟨Poly.set (V b).r n (ea + BitVec.ofNat 64 64),
      (V b).sp, (V b).ps, m' b, (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kst1 hR pcv pc' o 0#2 4 n vt true ea hdec hc hra hn hea hw ?_ ha hpc ho h4
  simp only [hm]
  exact h

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- The shape after a full block, for any view with the right memory and pointers. -/
theorem sh_next (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i : Nat} {V W : Vw} (h : Sh (E b) F lo out inp n key nonce P ctr i V) (hlt : 64 * (i + 1) < n)
    (hm : W.m = wblk V.m (out + BitVec.ofNat 64 (64 * i)) (dI key nonce ctr i V.m inp))
    (hsp : W.sp = V.sp) (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat ≤ 15 → W.v j = V.v j)
    (h0 : W.r 0#5 = out + BitVec.ofNat 64 (64 * (i + 1))) (h1 : W.r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 1)))
    (h29 : W.r 29#5 = V.r 29#5) (h31 : W.r 31#5 = V.r 31#5) :
    Sh (E b) F lo out inp n key nonce P ctr (i + 1) W := by
  have BM := blk_mem X b h (by omega) _ (fun j _ => rfl)
  exact ⟨⟨h29.trans h.frm.x29, hsp.trans h.frm.sp, by rw [hm]; exact BM.2.1, h31.trans h.frm.r31,
    fun j a c => by rw [hv j a c]; exact h.frm.v j a c, by rw [hm]; exact BM.1⟩,
    h0, h1, hlt, h.plen, h.nw, by rw [hm]; exact BM.2.2.1, by rw [hm]; exact BM.2.2.2⟩

theorem sh_shv (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {i j : Nat} {V : Vw} (M : Memory) (h : Sh (E b) F lo out inp n key nonce P ctr (i + j) (shv out inp V (i + j) M))
    (hlt : 64 * (i + j + 1) < n) :
    Sh (E b) F lo out inp n key nonce P ctr (i + j + 1)
      (shv out inp V (i + j + 1) (wblk M (out + BitVec.ofNat 64 (64 * (i + j))) (dI key nonce ctr (i + j) M inp))) :=
  by
  refine sh_next X b h hlt ?_ rfl (fun _ _ _ => rfl) ?_ ?_ ?_ ?_
  · rfl
  all_goals simp (config := { decide := true }) only [shv, Poly.set, if_true, if_false]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Round512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the double-round loops of the 512-byte path (`0x1009b4c`, `0x100a2a4`)

Each pass: two scalar double rounds and one double round of each of the six NEON threads.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem T5_eq (a : Nat) : T5 a = [BitVec.ofNat 5 a, BitVec.ofNat 5 (a + 1), BitVec.ofNat 5 (a + 2),
    BitVec.ofNat 5 (a + 3), BitVec.ofNat 5 (24 + a / 4)] := rfl

theorem T5_dist (a : Nat) (ha : a ∈ TH) : Dist (BitVec.ofNat 5 a) (BitVec.ofNat 5 (a + 1)) (BitVec.ofNat 5 (a + 2))
    (BitVec.ofNat 5 (a + 3)) (BitVec.ofNat 5 (24 + a / 4)) := by
  simp only [TH, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

theorem nbody2_dest : ∀ i ∈ nbody ++ nbody, wd i ∈ wregs := fun i hi => by
  rcases List.mem_append.mp hi with h | h <;> exact nbody_dest i h

theorem nbody2_all : ∀ j ∈ wregs, ∃ i ∈ nbody ++ nbody, wd i = j := fun j hj => by
  obtain ⟨i, hi, e⟩ := nbody_all j hj
  exact ⟨i, List.mem_append_left _ hi, e⟩

theorem nv_rstep2 (r : BitVec 5 → BitVec 64) :
    nv ((nbody ++ nbody).foldl rstep r) = Q772.iter 2 (nv r) := by
  rw [List.foldl_append, nv_rstep, nv_rstep, ← iter_inner, ← iter_inner]
  simp [Q772.iter]

theorem iter_add' (a b : Nat) (x : List (BitVec 32)) : Q772.iter a (Q772.iter b x) = Q772.iter (a + b) x := by
  induction a with
  | zero => simp [Q772.iter]
  | succ a ih => rw [iter_succ, ih, show a + 1 + b = (a + b) + 1 by omega, iter_succ]

/-- One pass of the body. -/
theorem body512_run (V : Vw) :
    let T := body512.foldl (fun V i => mf i V) V
    nv T.r = Q772.iter 2 (nv V.r) ∧ (∀ j ∈ wregs, T.r j = zx (lo32 (T.r j))) ∧
    (∀ j, j ∉ wregs → T.r j = V.r j) ∧ T.sp = V.sp ∧ T.m = V.m ∧ T.ps = V.ps ∧
    (∀ a ∈ TH, th T.v a = innerBlock (th V.v a)) ∧ (∀ j, j ∉ R5 → T.v j = V.v j) := by
  intro T
  have eT : T = _ := foldl_mf body512 V
  rw [body512_s] at eT
  rw [eT]
  refine ⟨nv_rstep2 _, fun j hj => rstep_zx _ _ j (nbody2_all j hj),
    fun j hj => rstep_other _ _ j (fun i hi e => hj (e ▸ nbody2_dest i hi)), rfl, rfl, rfl,
    fun a ha => th_step _ (T5 a) a _ (T5_eq a) (T5_dist a ha) _ (body512_c a ha) (body512_t a ha),
    fun j hj => ?_⟩
  refine vrun_other _ _ j (fun o ho e => hj ?_)
  have := List.all_eq_true.mp body512_vd o ho
  simp only [decide_eq_true_eq] at this
  exact e ▸ this

/-- A 512-byte round loop at `pcS` (the `sub x4` at word `o`). -/
theorem rounds512 {E : Bool → State} (hR : Run E s₀) (hra : RaOutN s₀) (o : Nat) (pcS : BitVec 64)
    (ha : pcS = BitVec.ofNat 64 (0x1001000 + o)) (hr : 0x197c ≤ o ∧ o + 0x668 ≤ 0xe000) (h4 : o % 4 = 0)
    (hrng : 0x1009360 ≤ pcS.toNat ∧ pcS.toNat + 0x668 ≤ 0x100ab58)
    (dsub : decode (word o) = some (Op.instr (.subi 4#5 4#5 1#12)))
    (dbody : ∀ n (hn : n < body512.length), decode (word (o + 4 + 4 * n)) = some body512[n])
    (dcb : decode (word (o + 0x664)) = some (.cbz .W64 true (.gpr 4#5) 0xfffffffffffff99c#64)) :
    ∀ c (V : Bool → Vw), 1 ≤ c → c ≤ 5 → (∀ b, (V b).r 4#5 = BitVec.ofNat 64 c) →
      (∀ b, Code (V b).m) →
      (∀ T : Bool → Vw, (∀ b, RDone5 (V b) c (T b)) → Reach k s₀ (fun b => mk (E b) (T b) (pcS + 0x668#64)) Q) →
      Reach k s₀ (fun b => mk (E b) (V b) pcS) Q := by
  have pB : pcS + BitVec.ofNat 64 (4 * (0 + 1)) = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
    rw [ha, ← BitVec.ofNat_add]; congr 1
  have pC : BitVec.ofNat 64 (0x1001000 + (o + 4)) + BitVec.ofNat 64 (4 * 408) = pcS + 0x664#64 := by
    rw [ha, ← BitVec.ofNat_add, show (0x664#64 : BitVec 64) = BitVec.ofNat 64 0x664 from rfl, ← BitVec.ofNat_add]
    congr 1
  have pC' : pcS + 0x664#64 = BitVec.ofNat 64 (0x1001000 + (o + 0x664)) := by
    rw [ha, show (0x664#64 : BitVec 64) = BitVec.ofNat 64 0x664 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]
  have pX : pcS + 0x664#64 + 4#64 = pcS + 0x668#64 := by rw [BitVec.add_assoc]; rfl
  have pL : pcS + 0x664#64 + 0xfffffffffffff99c#64 = pcS := by rw [BitVec.add_assoc]; simp
  have hraB : ∀ b n, n < 410 → pcS + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 :=
    hra.seg_q809l pcS 410 hrng.1 (by omega)
  have hraS : ∀ b n, n < 1 → pcS + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30 :=
    fun b n hn => hraB b n (by omega)
  have hraBody : ∀ b n, n < body512.length → BitVec.ofNat 64 (0x1001000 + (o + 4)) + BitVec.ofNat 64 (4 * n)
      ≠ (s₀ b).regs.read 30 := fun b n hn => by
    rw [body512_len] at hn
    have := hraB b (n + 1) (by omega)
    rw [← pB, BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (0 + 1) + 4 * n = 4 * (n + 1) by omega]
    exact this
  have hraC : ∀ b, pcS + 0x664#64 ≠ (s₀ b).regs.read 30 := fun b => by
    have := hraB b 409 (by omega); exact this
  intro c
  induction c with
  | zero => intro V h; omega
  | succ c ih =>
    intro V _ hc5 hx4 hc hQ
    -- sub x4, x4, #1
    refine kops hR [.subi 4#5 4#5 1#12] (by decide) o pcS (fun n hn => by
        obtain rfl : n = 0 := by simpa using hn
        simpa using dsub)
      ha (by simp; omega) h4 hc hraS ?_ (fun op h => op_sp_m op)
    simp only [List.foldl, Op.f, List.length_cons, List.length_nil]
    obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => setR (V b) 4#5 ((V b).r 4#5 - (1#12).zeroExtend 64) :=
      ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (setR (V b) 4#5 ((V b).r 4#5 - (1#12).zeroExtend 64))
      (pcS + BitVec.ofNat 64 (4 * (0 + 1)))) = fun b => mk (E b) (V1 b) (BitVec.ofNat 64 (0x1001000 + (o + 4))) by
        rw [hV1, pB]]
    have x4_1 : ∀ b, (V1 b).r 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [hV1]; simp only [setR_r, Poly.set, if_true, hx4 b]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : c < 2 ^ 64 := by omega
      show (2 ^ 64 - 1 + (c + 1) % 2 ^ 64) % 2 ^ 64 = c % 2 ^ 64
      omega
    have hc1 : ∀ b, Code (V1 b).m := fun b => by rw [hV1]; exact hc b
    -- the body
    refine kmix hR body512 body512_mok (o + 4) _ (fun n hn => dbody n hn) rfl
      (by rw [body512_len]; omega) (by omega) hc1 hraBody ?_
    rw [body512_len, pC]
    obtain ⟨V2, hV2⟩ : ∃ V2 : Bool → Vw, V2 = fun b => body512.foldl (fun V i => mf i V) (V1 b) := ⟨_, rfl⟩
    rw [show (fun b => mk (E b) (body512.foldl (fun V i => mf i V) (V1 b)) (pcS + 0x664#64))
      = fun b => mk (E b) (V2 b) (pcS + 0x664#64) by rw [hV2]]
    have K : ∀ b, _ := fun b => body512_run (V1 b)
    have v1v : ∀ b, (V1 b).v = (V b).v := fun b => by rw [hV1]; rfl
    have x42 : ∀ b, (V2 b).r 4#5 = BitVec.ofNat 64 c := fun b => by
      rw [hV2, (K b).2.2.1 4#5 (by decide)]; exact x4_1 b
    have rd : ∀ b, nv (V2 b).r = Q772.iter 2 (nv (V b).r) ∧ (∀ j ∈ wregs, (V2 b).r j = zx (lo32 ((V2 b).r j))) ∧
        (∀ j, j ∉ wregs → j ≠ 4#5 → (V2 b).r j = (V b).r j) ∧ (V2 b).sp = (V b).sp ∧ (V2 b).m = (V b).m ∧
        (V2 b).ps = (V b).ps ∧ (∀ a ∈ TH, th (V2 b).v a = Q772.iter 1 (th (V b).v a)) ∧
        (∀ j, j ∉ R5 → (V2 b).v j = (V b).v j) := by
      intro b
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := K b
      have i1 : ∀ x, Q772.iter 1 x = innerBlock x := fun x => by simp [Q772.iter]
      simp only [i1]
      refine ⟨?_, fun j hj => by rw [hV2]; exact a2 j hj, fun j hj h4' => ?_, ?_, ?_, ?_, fun a ha => ?_,
        fun j hj => ?_⟩
      · rw [hV2]; simp only; rw [a1, hV1]; simp only [setR_r]
        exact congrArg (Q772.iter 2) (nv_set4 _ _)
      · rw [hV2]; simp only; rw [a3 j hj, hV1]; simp only [setR_r, Poly.set, if_neg h4']
      · rw [hV2]; simp only; rw [a4, hV1]; rfl
      · rw [hV2]; simp only; rw [a5, hV1]; rfl
      · rw [hV2]; simp only; rw [a6, hV1]; rfl
      · rw [hV2]; simp only; rw [a7 a ha, v1v]
      · rw [hV2]; simp only; rw [a8 j hj, v1v]
    have hc2 : ∀ b, Code (V2 b).m := fun b => by rw [(rd b).2.2.2.2.1]; exact hc b
    -- cbnz x4
    by_cases hc0 : c = 0
    · subst hc0
      refine kpure_q809l hR (fun b => V2 b) (pcS + 0x664#64) (pcS + 0x668#64) (o + 0x664) _ dcb hc2 hraC
        (fun b => ex_cbnz _ _ _ _ _ rfl _ (by rw [x42 b, if_pos rfl, pX])) ?_ pC' (by omega) (by omega)
      exact hQ V2 (fun b => ⟨x42 b, by rw [(rd b).1], (rd b).2.1, (rd b).2.2.1, (rd b).2.2.2.1,
        (rd b).2.2.2.2.1, (rd b).2.2.2.2.2.1, (rd b).2.2.2.2.2.2.1, (rd b).2.2.2.2.2.2.2⟩)
    · refine kpure_q809l hR (fun b => V2 b) (pcS + 0x664#64) pcS (o + 0x664) _ dcb hc2 hraC
        (fun b => ex_cbnz _ _ _ _ _ rfl _ (by
          rw [x42 b, if_neg, pL]
          intro e
          have := congrArg BitVec.toNat e
          rw [BitVec.toNat_ofNat] at this
          simp at this; omega)) ?_ pC' (by omega) (by omega)
      refine ih V2 (by omega) (by omega) x42 hc2 (fun T hT => hQ T (fun b => ?_))
      obtain ⟨v1, z1, o1, s1, m1, p1, t1, w1⟩ := rd b
      refine ⟨(hT b).x4, ?_, (hT b).zx, fun j hj h4' => ((hT b).oth j hj h4').trans (o1 j hj h4'),
        (hT b).sp.trans s1, (hT b).m.trans m1, (hT b).ps.trans p1, fun a ha => ?_,
        fun j hj => ((hT b).voth j hj).trans (w1 j hj)⟩
      · rw [(hT b).vec, v1, iter_add']; congr 1
      · rw [(hT b).t a ha, t1 a ha, iter_add']

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Setup
/-!
# q794n: the 256-byte path's setup (`0x100938c .. 0x10093bc`), into the loop head `0x10093c0`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem rd128_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 16 → P (x + BitVec.ofNat 64 i)) : m'.read128 x = m.read128 x := by
  unfold Mem.read128
  rw [Q772.read64_congr_q809l h x (fun i hi => hx i (by omega)),
    Q772.read64_congr_q809l h (x + 8#64) (fun i hi => by rw [Cx.fadd_q809l 8 i x]; exact hx _ (by omega))]

end Q794N
end

section
-- module Solutions.Q809L.Q794N.SMem
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `stp`/`str`/`ldp` of SIMD registers at `[sp, #off]`
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem evSp (E : State) (V : Vw) (pc off ea : BitVec 64) (h : V.sp + off = ea) :
    evalAddrMode (mk E V pc) (.Offset .sp off) = (ea, none) := by
  have hr : (mk E V pc).readReg64 .sp = V.sp := rfl
  simp only [evalAddrMode, hr, h]

/-- `str q_t, [sp, #off]`. -/
theorem kstrQ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t : BitVec 5) (off ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.strSimd .Q128 t (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 16)
    (hm : ∀ b, m' b = (V b).m.write128 ea ((V b).v t))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 16 = true := fun b => canWrite_rw_q809l (hw1 b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 16] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b, Bool.not_true,
      Bool.false_eq_true, if_false, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b,
      Bool.not_true, Bool.false_eq_true, if_false]

/-- `ldp q_t1, q_t2, [sp, #off]`. -/
theorem kldpQ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t1 t2 : BitVec 5) (off ea : BitVec 64)
    (hdec : decode (word o) = some (.ldpSimd .Q128 t1 t2 (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 16 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 16#64) 16 = true)
    (h : Reach k s₀ (fun b => mk (E b) (setVr (setVr (V b) t1 ((V b).m.read128 ea)) t2
      ((V b).m.read128 (ea + 16#64))) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 16 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 16#64) 16 = true := hr2
  refine kstep hR _ pcv pc' o _ [.memRead ea 16, .memRead (ea + 16#64) 16] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]
    rw [show (BitVec.ofNat 64 16 : BitVec 64) = 16#64 from rfl, c2 b]
    rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Inv512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem inb' (a : BitVec 64) (len j : Nat) (h : a.toNat + len ≤ 2 ^ 64) (hj : j < len) :
    InBuf (a, len) (a + BitVec.ofNat 64 j) := by
  show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + len
  have := a.isLt
  rw [toNat_add_of_q809l a j (by omega)]
  omega

/-- `Sh` survives writes below the saved registers. -/
theorem sh_stk (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {j : Nat} {R : Vw} {M M' : Memory}
    (h : Sh (E b) F lo out inp n key nonce P ctr j (shv out inp R j M)) (w : Wrote (Lo5 lo F) M M') :
    Sh (E b) F lo out inp n key nonce P ctr j (shv out inp R j M') := by
  have hon := X.on
  have hin := X.inn
  have fs := X.fsz
  refine ⟨⟨h.frm.x29, h.frm.sp, fun q hq => ?_, h.frm.r31, h.frm.v, h.frm.w.trans_q809l (w.mono fun a h => Or.inr h.1)⟩,
    h.x0, h.x1, h.lt, h.plen, h.nw, ?_, ?_⟩
  · rw [← h.frm.sv q hq]
    show M'.read64 _ = M.read64 _
    refine Q772.read64_congr_q809l (P := fun a => ¬ Lo5 lo F a) (fun a ha => w.rd a ha) _ (fun t ht => ?_)
    rintro ⟨-, h2⟩
    rw [Cx.fadd_q809l, toNat_add_of_q809l F _ (by omega)] at h2
    omega
  · rw [← h.outm]
    show readBytes M' _ _ = readBytes M _ _
    unfold readBytes
    refine List.map_congr_left fun t ht => w.rd _ fun hl => X.nso _ (inb' out n t hon ?_) hl.1
    have := h.lt; have := List.mem_range.mp ht; omega
  · rw [← h.inm]
    show readBytes M' _ _ = readBytes M _ _
    unfold readBytes
    refine List.map_congr_left fun t ht => w.rd _ fun hl => X.nsi _ ?_ hl.1
    have := h.lt
    have := List.mem_range.mp ht
    have e := toNat_add_of_q809l inp (64 * j) (by omega)
    rw [Cx.fadd_q809l]
    exact inb' inp n _ hin (by omega)

theorem off_out (x a : BitVec 64) (o len : Nat) (hx : ¬ (o ≤ x.toNat ∧ x.toNat < o + len))
    (ha1 : o ≤ a.toNat) (ha2 : a.toNat + 8 ≤ o + len) (hn : o + len ≤ 2 ^ 64) : Off x a 8 := by
  unfold Off
  have := x.isLt
  rw [BitVec.toNat_sub]
  by_cases h : x.toNat < o
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + x.toNat = 2 ^ 64 + (x.toNat - a.toNat) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- A full output block leaves the bytes outside the output buffer alone. -/
theorem wblk_rd8 (hon : out.toNat + n ≤ 2 ^ 64) (m : Memory) (j : Nat) (D : Nat → BitVec 64)
    (hj : 64 * (j + 1) ≤ n) (x : BitVec 64) (hx : ¬ InBuf (out, n) x) :
    (wblk m (out + BitVec.ofNat 64 (64 * j)) D).read8 x = m.read8 x := by
  have hx' : ¬ (out.toNat ≤ x.toNat ∧ x.toNat < out.toNat + n) := hx
  have ad : ∀ q, q < 8 → (adr (out + BitVec.ofNat 64 (64 * j)) q).toNat = out.toNat + 64 * j + 8 * q := by
    intro q hq
    rw [adr_eq _ _ hq, Cx.fadd_q809l, toNat_add_of_q809l _ _ (by omega)]; omega
  have of : ∀ q, q < 8 → Off x (adr (out + BitVec.ofNat 64 (64 * j)) q) 8 := fun q hq =>
    off_out x _ out.toNat n hx' (by rw [ad q hq]; omega) (by rw [ad q hq]; omega) hon
  unfold wblk
  rw [read8_write64_off_q809l _ _ _ _ (of 7 (by omega)), read8_write64_off_q809l _ _ _ _ (of 6 (by omega)),
    read8_write64_off_q809l _ _ _ _ (of 5 (by omega)), read8_write64_off_q809l _ _ _ _ (of 4 (by omega)),
    read8_write64_off_q809l _ _ _ _ (of 3 (by omega)), read8_write64_off_q809l _ _ _ _ (of 2 (by omega)),
    read8_write64_off_q809l _ _ _ _ (of 1 (by omega)), read8_write64_off_q809l _ _ _ _ (of 0 (by omega))]

/-- Stack addresses of the 512-byte frame. -/
theorem gtn (hlo : 128 ≤ F.toNat) (c : Nat) (hc : c < 288) (fs : F.toNat + 160 < 2 ^ 64) :
    (F - 128#64 + BitVec.ofNat 64 c).toNat = F.toNat - 128 + c := by
  have e : (F - 128#64).toNat = F.toNat - 128 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [toNat_add_of_q809l _ _ (by omega), e]

theorem gstk (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 288) :
    stackBelow lo (F + 160#64) (F - 128#64 + BitVec.ofNat 64 c) := by
  have fs := X.fsz
  show lo.toNat ≤ _ ∧ _ < (F + BitVec.ofNat 64 160).toNat
  rw [gtn (by omega) c hc fs, toNat_add_of_q809l _ _ (by omega)]; omega

theorem gF (c : Nat) (hc : 128 ≤ c) : F - 128#64 + BitVec.ofNat 64 c = F + BitVec.ofNat 64 (c - 128) := by
  rw [show c = 128 + (c - 128) by omega, ← Cx.fadd_q809l, BitVec.sub_add_cancel, Nat.add_sub_cancel_left]

/-- Out-of-buffer bytes of the 512-byte frame. -/
theorem gno (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 288) :
    ¬ InBuf (out, n) (F - 128#64 + BitVec.ofNat 64 c) := fun h => X.nso _ h (gstk X hlo c hc)

/-- A full output block leaves a stack quadword alone. -/
theorem wblk_rd128 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (j : Nat)
    (D : Nat → BitVec 64) (hj : 64 * (j + 1) ≤ n) (c : Nat) (hc : c + 16 ≤ 288) :
    (wblk m (out + BitVec.ofNat 64 (64 * j)) D).read128 (F - 128#64 + BitVec.ofNat 64 c) =
      m.read128 (F - 128#64 + BitVec.ofNat 64 c) :=
  rd128_congr (P := fun x => ¬ InBuf (out, n) x) (fun x hx => wblk_rd8 X.on m j D hj x hx) _
    (fun t ht => by rw [gadd_q809l]; exact gno X hlo _ (by omega))

theorem wblk_rd64 (X : Cx E F lo out inp n) (m : Memory) (j : Nat)
    (D : Nat → BitVec 64) (hj : 64 * (j + 1) ≤ n) (c : Nat) (hc : c + 8 ≤ 160) :
    (wblk m (out + BitVec.ofNat 64 (64 * j)) D).read64 (F + BitVec.ofNat 64 c) =
      m.read64 (F + BitVec.ofNat 64 c) :=
  Q772.read64_congr_q809l (P := fun x => ¬ InBuf (out, n) x) (fun x hx => wblk_rd8 X.on m j D hj x hx) _
    (fun t ht => by rw [Cx.fadd_q809l]; exact fun h => X.nso _ h (X.stk _ (by omega)))

/-- The round loops keep the shared state. -/
theorem rounds5 (X : Cx E F lo out inp n) (raN : RaOutN E) (o : Nat) (pcS : BitVec 64)
    (ha : pcS = BitVec.ofNat 64 (0x1001000 + o)) (hr : 0x197c ≤ o ∧ o + 0x668 ≤ 0xe000) (h4 : o % 4 = 0)
    (hrng : 0x1009360 ≤ pcS.toNat ∧ pcS.toNat + 0x668 ≤ 0x100ab58)
    (dsub : decode (word o) = some (Op.instr (.subi 4#5 4#5 1#12)))
    (dbody : ∀ n (hn : n < body512.length), decode (word (o + 4 + 4 * n)) = some body512[n])
    (dcb : decode (word (o + 0x664)) = some (.cbz .W64 true (.gpr 4#5) 0xfffffffffffff99c#64))
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i j c : Nat) (V : Bool → Vw)
    (hV : ∀ b, B5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i j c (V b))
    (cont : ∀ T : Bool → Vw, (∀ b, A5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i j (5 + c) (T b)) →
      Reach k E (fun b => mk (E b) (T b) (pcS + 0x668#64)) Q) :
    Reach k E (fun b => mk (E b) (V b) pcS) Q := by
  refine rounds512 X.hR raN o pcS ha hr h4 hrng dsub dbody dcb 5 V (by omega) (by omega) (fun b => (hV b).x4)
    (fun b => X.code' (hV b).c5.sh.frm.w) (fun T hT => cont T (fun b => ?_))
  have h := hV b
  have t := hT b
  have rr : ∀ j : BitVec 5, j ∉ wregs → j ≠ 4#5 → (T b).r j = (V b).r j := t.oth
  refine ⟨⟨?_, ?_, ?_, h.c5.ge, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, ?_, ?_, ?_⟩, ?_, t.zx, ?_⟩
  · rw [t.m]; exact h.c5.sh
  · rw [rr _ (by decide) (by decide)]; exact h.c5.x0
  · rw [rr _ (by decide) (by decide)]; exact h.c5.x1
  · rw [rr _ (by decide) (by decide)]; exact h.c5.x2
  · rw [t.ps]; exact h.c5.ps
  · rw [rr _ (by decide) (by decide)]; exact h.c5.x29
  · rw [rr _ (by decide) (by decide)]; exact h.c5.r31
  · rw [t.sp]; exact h.c5.sp
  · have hj := sreg_ok _ (List.getElem_mem (show q < sreg.length by simp [sreg]; omega))
    rw [rr _ hj.1 hj.2.1]; exact h.c5.st q hq
  · rw [t.m]; exact h.c5.sd
  · rw [t.m, t.voth 30#5 (by decide)]; exact h.c5.d30
  · rw [t.voth 31#5 (by decide)]; exact h.c5.one
  · rw [t.m]; exact h.c5.dsv
  · rw [t.vec, h.nv]
  · intro a ha
    rw [t.t a ha, h.t a ha, iter_add']

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Stk5
/-!
# q794n: 128-bit stack stores and loads of the 512-byte frame
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem r8w128 (m : Memory) (a y : BitVec 64) (v : BitVec 128) (h : Off y a 16) :
    (m.write128 a v).read8 y = m.read8 y := by
  unfold Mem.write128
  have h1 : Off y a 8 := by unfold Off at h ⊢; omega
  have h2 : Off y (a + 8#64) 8 := by
    unfold Off at h ⊢
    rw [BitVec.toNat_sub] at h ⊢
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := a.isLt; have := y.isLt
    omega
  simp only []
  rw [read8_write64_off_q809l _ _ _ _ h2, read8_write64_off_q809l _ _ _ _ h1]

theorem rd128_w128 (m : Memory) (a : BitVec 64) (v : BitVec 128) : (m.write128 a v).read128 a = v := by
  unfold Mem.read128 Mem.write128
  simp only []
  have ap : Apart a 8 (a + 8#64) 8 := by
    intro i hi
    unfold Off
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (a := i) (by omega)]
    omega
  rw [read64_write64_same_q809l, read64_write64_apart_q809l _ _ _ _ ap, read64_write64_same_q809l]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  simp only [Nat.shiftRight_zero]
  omega

theorem lb_lo5 {lo F a : BitVec 64} (h : Lb lo F a) : Lo5 lo F a := ⟨h.1, by have := h.2; omega⟩

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem goff (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (x c : Nat) (hx : x < 288)
    (hc : c < 288) (h : c + 16 ≤ x ∨ x < c) :
    Off (F - 128#64 + BitVec.ofNat 64 x) (F - 128#64 + BitVec.ofNat 64 c) 16 := by
  unfold Off
  have fs := X.fsz
  rw [BitVec.toNat_sub, gtn (by omega) x hx fs, gtn (by omega) c hc fs]
  rcases h with h | h
  · rw [show 2 ^ 64 - (F.toNat - 128 + c) + (F.toNat - 128 + x) = 2 ^ 64 + (x - c) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A stack quadword after a store to another stack quadword. -/
theorem g128 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (c x : Nat)
    (v : BitVec 128) (hx : x + 16 ≤ 288) (hc : c < 288) (h : c + 16 ≤ x ∨ x + 16 ≤ c) :
    (m.write128 (F - 128#64 + BitVec.ofNat 64 c) v).read128 (F - 128#64 + BitVec.ofNat 64 x) =
      m.read128 (F - 128#64 + BitVec.ofNat 64 x) :=
  rd128_congr (P := fun y => Off y (F - 128#64 + BitVec.ofNat 64 c) 16) (fun y hy => r8w128 m _ y v hy) _
    (fun t ht => by rw [gadd_q809l]; exact goff X hlo _ c (by omega) hc (by omega))

/-- A saved `d` register after a store below `F`. -/
theorem g64 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (c q : Nat)
    (v : BitVec 128) (hc : c + 16 ≤ 128) (hq : q < 8) :
    (m.write128 (F - 128#64 + BitVec.ofNat 64 c) v).read64 (F + BitVec.ofNat 64 (8 * q)) =
      m.read64 (F + BitVec.ofNat 64 (8 * q)) := by
  rw [← Nat.add_sub_cancel_left (n := 128) (m := 8 * q), ← gF _ (by omega)]
  exact Q772.read64_congr_q809l (P := fun y => Off y (F - 128#64 + BitVec.ofNat 64 c) 16) (fun y hy => r8w128 m _ y v hy) _
    (fun t ht => by rw [gadd_q809l]; exact goff X hlo _ c (by omega) (by omega) (by omega))

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Head512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the head of a 512-byte pass (`0x1009a9c .. 0x1009b48`)

The six NEON threads and the scalar block set up, the counter rows of the first three threads
stored at `G + 0x30 .. G + 0x60`, `x4 = 5`, `subs x2, x2, #0x200`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem nv_kr (r : BitVec 5 → BitVec 64) (S : List (BitVec 32)) (hS : S.length = 16)
    (h : ∀ q (hq : q < 8), r (kra[q]'(by simp [kra]; omega)) = zx (lo32 (sw S q)) ∧
      r (krb[q]'(by simp [krb]; omega)) = sw S q >>> 32) : nv r = S := by
  have a0 : r 5#5 = zx (lo32 (sw S 0)) := (h 0 (by omega)).1
  have b0 : r 6#5 = sw S 0 >>> 32 := (h 0 (by omega)).2
  have a1 : r 7#5 = zx (lo32 (sw S 1)) := (h 1 (by omega)).1
  have b1 : r 8#5 = sw S 1 >>> 32 := (h 1 (by omega)).2
  have a2 : r 9#5 = zx (lo32 (sw S 2)) := (h 2 (by omega)).1
  have b2 : r 10#5 = sw S 2 >>> 32 := (h 2 (by omega)).2
  have a3 : r 11#5 = zx (lo32 (sw S 3)) := (h 3 (by omega)).1
  have b3 : r 12#5 = sw S 3 >>> 32 := (h 3 (by omega)).2
  have a4 : r 13#5 = zx (lo32 (sw S 4)) := (h 4 (by omega)).1
  have b4 : r 14#5 = sw S 4 >>> 32 := (h 4 (by omega)).2
  have a5 : r 15#5 = zx (lo32 (sw S 5)) := (h 5 (by omega)).1
  have b5 : r 16#5 = sw S 5 >>> 32 := (h 5 (by omega)).2
  have a6 : r 17#5 = zx (lo32 (sw S 6)) := (h 6 (by omega)).1
  have b6 : r 19#5 = sw S 6 >>> 32 := (h 6 (by omega)).2
  have a7 : r 20#5 = zx (lo32 (sw S 7)) := (h 7 (by omega)).1
  have b7 : r 21#5 = sw S 7 >>> 32 := (h 7 (by omega)).2
  unfold nv nvec
  simp only [a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7]
  simp only [sw, lo32_zx_q809l, lo32_pk, hi_pk]
  exact (st16 S hS).symm

theorem setW_kr (V : Vw) (q : Nat) (hq : q < 8) :
    (setW.foldl (fun V op => op.f V) V).r (kra[q]'(by simp [kra]; omega)) =
      zx (lo32 (V.r (sreg[q]'(by simp [sreg]; omega)))) ∧
    (setW.foldl (fun V op => op.f V) V).r (krb[q]'(by simp [krb]; omega)) =
      V.r (sreg[q]'(by simp [sreg]; omega)) >>> 32 := by
  obtain _|_|_|_|_|_|_|_|q := q
  all_goals first
    | omega
    | (simp (config := { decide := true }) only [setW, List.foldl, Op.f, setR_r, Poly.set, if_true, if_false,
        kra, krb, sreg, List.getElem_cons_zero, List.getElem_cons_succ] <;> exact ⟨rfl, rfl⟩)

theorem setW_oth (V : Vw) (j : BitVec 5) (hj : j ∉ wregs) :
    (setW.foldl (fun V op => op.f V) V).r j = V.r j := by
  simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp only [setW, List.foldl, Op.f, setR_r, Poly.set, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1,
    hj.2.2.2.2.2.1, hj.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.1,
    hj.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hj.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hj.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, if_false]

theorem setW_nv (V : Vw) (S : List (BitVec 32)) (hS : S.length = 16)
    (h : ∀ q (hq : q < 8), V.r (sreg[q]'(by simp [sreg]; omega)) = sw S q) :
    nv (setW.foldl (fun V op => op.f V) V).r = S :=
  nv_kr _ S hS fun q hq => by rw [(setW_kr V q hq).1, (setW_kr V q hq).2, h q hq]; exact ⟨rfl, rfl⟩

theorem head5_ok : head5.all MI.ok = true := by decide +kernel
theorem mv22_ok : mv22.all MI.ok = true := by decide +kernel
theorem mz4_ok : mz4.all MI.ok = true := by decide +kernel
theorem head5_s : MI.sops head5 = setW := rfl
theorem head5_v : MI.vops head5 = [.mov 0 24, .mov 4 24, .mov 8 24, .mov 12 24, .mov 16 24, .mov 20 24,
    .mov 1 25, .mov 5 25, .mov 9 25, .mov 13 25, .mov 17 25, .mov 21 25, .mov 3 27, .mov 7 28, .mov 11 29,
    .mov 15 30, .mov 2 26, .mov 6 26, .add 19 3 31, .add 23 7 31, .mov 10 26, .mov 14 26, .mov 18 26] := by
  decide +kernel
theorem mv22_v : MI.vops mv22 = [.mov 22 26] := by decide +kernel

/-- The NEON threads after the head. -/
theorem head5_eval (v : BitVec 5 → BitVec 128) :
    th (vrun (MI.vops head5 ++ MI.vops mv22) v) 0 = rows (v 24#5) (v 25#5) (v 26#5) (v 27#5) ∧
    th (vrun (MI.vops head5 ++ MI.vops mv22) v) 4 = rows (v 24#5) (v 25#5) (v 26#5) (v 28#5) ∧
    th (vrun (MI.vops head5 ++ MI.vops mv22) v) 8 = rows (v 24#5) (v 25#5) (v 26#5) (v 29#5) ∧
    th (vrun (MI.vops head5 ++ MI.vops mv22) v) 12 = rows (v 24#5) (v 25#5) (v 26#5) (v 30#5) ∧
    th (vrun (MI.vops head5 ++ MI.vops mv22) v) 16 =
      rows (v 24#5) (v 25#5) (v 26#5) (vadd (v 27#5) (v 31#5)) ∧
    th (vrun (MI.vops head5 ++ MI.vops mv22) v) 20 =
      rows (v 24#5) (v 25#5) (v 26#5) (vadd (v 28#5) (v 31#5)) ∧
    ∀ j : BitVec 5, 24 ≤ j.toNat → vrun (MI.vops head5 ++ MI.vops mv22) v j = v j := by
  rw [head5_v, mv22_v]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  all_goals try (simp [th, vrun, VOp.f, vupd]; done)
  have ne : ∀ t : BitVec 5, t.toNat < 24 → (j = t) = False := fun t ht => eq_false (fun h => by subst h; omega)
  simp only [vrun, List.foldl, List.cons_append, List.nil_append, VOp.f, vupd]
  simp only [ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide), ne 3#5 (by decide), ne 4#5 (by decide),
    ne 5#5 (by decide), ne 6#5 (by decide), ne 7#5 (by decide), ne 8#5 (by decide), ne 9#5 (by decide),
    ne 10#5 (by decide), ne 11#5 (by decide), ne 12#5 (by decide), ne 13#5 (by decide), ne 14#5 (by decide),
    ne 15#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 18#5 (by decide), ne 19#5 (by decide),
    ne 20#5 (by decide), ne 21#5 (by decide), ne 22#5 (by decide), ne 23#5 (by decide),
    ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide),
    ne 5 (by decide), ne 6 (by decide), ne 7 (by decide), ne 8 (by decide), ne 9 (by decide),
    ne 10 (by decide), ne 11 (by decide), ne 12 (by decide), ne 13 (by decide), ne 14 (by decide),
    ne 15 (by decide), ne 16 (by decide), ne 17 (by decide), ne 18 (by decide), ne 19 (by decide),
    ne 20 (by decide), ne 21 (by decide), ne 22 (by decide), ne 23 (by decide), if_false]

theorem head5_hi (v : BitVec 5 → BitVec 128) (j : BitVec 5) (hj : 24 ≤ j.toNat) :
    vrun (MI.vops head5) v j = v j := by
  rw [head5_v]
  have ne : ∀ t : BitVec 5, t.toNat < 24 → (j = t) = False := fun t ht => eq_false (fun h => by subst h; omega)
  simp only [vrun, List.foldl, VOp.f, vupd]
  simp only [ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide), ne 3#5 (by decide), ne 4#5 (by decide),
    ne 5#5 (by decide), ne 6#5 (by decide), ne 7#5 (by decide), ne 8#5 (by decide), ne 9#5 (by decide),
    ne 10#5 (by decide), ne 11#5 (by decide), ne 12#5 (by decide), ne 13#5 (by decide), ne 14#5 (by decide),
    ne 15#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 18#5 (by decide), ne 19#5 (by decide),
    ne 20#5 (by decide), ne 21#5 (by decide), ne 22#5 (by decide), ne 23#5 (by decide),
    ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide),
    ne 5 (by decide), ne 6 (by decide), ne 7 (by decide), ne 8 (by decide), ne 9 (by decide),
    ne 10 (by decide), ne 11 (by decide), ne 12 (by decide), ne 13 (by decide), ne 14 (by decide),
    ne 15 (by decide), ne 16 (by decide), ne 17 (by decide), ne 18 (by decide), ne 19 (by decide),
    ne 20 (by decide), ne 21 (by decide), ne 22 (by decide), ne 23 (by decide), if_false]

theorem iter_zero' (x : List (BitVec 32)) : Q772.iter 0 x = x := by simp [Q772.iter]

theorem ctr_add (ctr : BitVec 32) (a b : Nat) :
    ctr + BitVec.ofNat 32 a + BitVec.ofNat 32 b = ctr + BitVec.ofNat 32 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 4000000 in
theorem head512 (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, O5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, B5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i i 0 (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x1009b4c#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x1009a9c#64) Q := by
  have hR := X.hR
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).sh.frm.w
  have w0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (V b).m := fun b => (hV b).sh.frm.w
  refine kmi_q809l hR head5 head5_ok 0x8a9c 0x1009a9c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN.seg_q809l _ 39 (by decide) (by decide)) ?_
  obtain ⟨V1, hV1⟩ : ∃ V1 : Bool → Vw, V1 = fun b => (⟨(setW.foldl (fun V op => op.f V) (V b)).r, (V b).sp,
      (V b).ps, (V b).m, vrun (MI.vops head5) (V b).v⟩ : Vw) := ⟨_, rfl⟩
  rw [show (fun b => mk (E b) (head5.foldl (fun V x => x.f V) (V b))
      (0x1009a9c#64 + BitVec.ofNat 64 (4 * head5.length))) = fun b => mk (E b) (V1 b) 0x1009b38#64 by
    funext b; rw [foldl_mi_q809l, head5_s, hV1]; rfl]
  have V1m : ∀ b, (V1 b).m = (V b).m ∧ (V1 b).sp = (V b).sp ∧ (V1 b).ps = (V b).ps := fun b => by
    rw [hV1]; exact ⟨rfl, rfl, rfl⟩
  -- stp q27, q28, [sp, #0x30]
  obtain ⟨m1, hm1⟩ : ∃ m1 : Bool → Memory, m1 = fun b =>
      ((V b).m.write128 (F - 128#64 + BitVec.ofNat 64 48) ((V1 b).v 27#5)).write128
        (F - 128#64 + BitVec.ofNat 64 64) ((V1 b).v 28#5) := ⟨_, rfl⟩
  refine kstpQ_q809l hR 0x1009b38#64 0x1009b3c#64 0x8b38 27#5 28#5 0x30#64 (F - 128#64 + BitVec.ofNat 64 48) m1
    (by decide +kernel) (fun b => by rw [(V1m b).1]; exact hc b) (raN.at_q809l _)
    (fun b => by rw [(V1m b).2.1, (hV b).sp]; exact gal_q809l X hlo)
    (fun b => by rw [(V1m b).2.1, (hV b).sp])
    (fun b => by rw [(V1m b).1]; exact grw_q809l X hlo b (w0 b) 48 16 (by omega))
    (fun b => by rw [(V1m b).1, gadd_q809l]; exact grw_q809l X hlo b (w0 b) 64 16 (by omega))
    (fun b => by rw [hm1, (V1m b).1, gadd_q809l]) ?_
  -- mov v22, v26
  refine kmi_q809l hR mv22 mv22_ok 0x8b3c 0x1009b3c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) (fun b => ?_) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  · show Code (m1 b)
    rw [hm1]
    exact X.code' (lb_ar_q809l (w0 b) (gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (Wrote.refl_q809l _ _) 48 (by omega) _)
      64 (by omega) _))
  rw [show (0x1009b3c#64 + BitVec.ofNat 64 (4 * mv22.length)) = 0x1009b40#64 from rfl]
  simp only [foldl_mi_q809l]
  -- str q29, [sp, #0x50]
  obtain ⟨m2, hm2⟩ : ∃ m2 : Bool → Memory, m2 = fun b =>
      (m1 b).write128 (F - 128#64 + BitVec.ofNat 64 80) ((V1 b).v 29#5) := ⟨_, rfl⟩
  have W2 : ∀ b, Wrote (Lb lo F) (V b).m (m2 b) := fun b => by
    rw [hm2, hm1]
    exact gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (Wrote.refl_q809l _ _) 48 (by omega) _)
      64 (by omega) _) 80 (by omega) _
  have c1 : ∀ b, Code (m1 b) := fun b => by
    rw [hm1]
    exact X.code' (lb_ar_q809l (w0 b) (gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (Wrote.refl_q809l _ _) 48 (by omega) _)
      64 (by omega) _))
  refine kstrQ hR 0x1009b40#64 0x1009b44#64 0x8b40 29#5 0x50#64 (F - 128#64 + BitVec.ofNat 64 80) m2
    (by decide +kernel) (fun b => c1 b) (raN.at_q809l _)
    (fun b => by show ((V1 b).sp &&& _) = _; rw [(V1m b).2.1, (hV b).sp]; exact gal_q809l X hlo)
    (fun b => by show (V1 b).sp + _ = _; rw [(V1m b).2.1, (hV b).sp])
    (fun b => by
      show RwN (m1 b) _ _
      rw [hm1]
      exact (gw128_q809l X hlo b (w0 b) (gw128_q809l X hlo b (w0 b) (Wrote.refl_q809l _ _) 48 (by omega) _) 64 (by omega) _).rwN_q809l
        (grw_q809l X hlo b (w0 b) 80 16 (by omega)))
    (fun b => by
      rw [hm2]; show _ = (m1 b).write128 _ (vrun (MI.vops mv22) (V1 b).v 29#5)
      rw [mv22_v]; rfl) ?_
  have c2 : ∀ b, Code (m2 b) := fun b => X.code' (lb_ar_q809l (w0 b) (W2 b))
  -- movz x4, #5
  refine kmi_q809l hR mz4 mz4_ok 0x8b44 0x1009b44#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) (fun b => c2 b) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  rw [show (0x1009b44#64 + BitVec.ofNat 64 (4 * mz4.length)) = 0x1009b48#64 from rfl]
  -- subs x2, x2, #0x200
  refine kpure_q809l hR _ 0x1009b48#64 0x1009b4c#64 0x8b48 _ (by decide +kernel) (fun b => c2 b) (raN.at_q809l _)
    (fun b => ex_subsi _ _ _ 2#5 2#5 0x200#12 rfl rfl) ?_
  refine cont _ (fun b => ?_)
  have h := hV b
  show B5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i i 0
    ⟨Poly.set (Poly.set (V1 b).r 4#5 ((0x0005#16).zeroExtend 64)) 2#5
      (Poly.set (V1 b).r 4#5 ((0x0005#16).zeroExtend 64) 2#5 - (0x200#12).zeroExtend 64),
     (V1 b).sp, cmpf (Poly.set (V1 b).r 4#5 ((0x0005#16).zeroExtend 64) 2#5) ((0x200#12).zeroExtend 64),
     m2 b, vrun (MI.vops mv22) (V1 b).v⟩
  have V1r : (V1 b).r = (setW.foldl (fun V op => op.f V) (V b)).r := by rw [hV1]
  have V1v : (V1 b).v = vrun (MI.vops head5) (V b).v := by rw [hV1]
  have rr : ∀ j : BitVec 5, j ∉ wregs → j ≠ 4#5 → j ≠ 2#5 →
      Poly.set (Poly.set (V1 b).r 4#5 ((0x0005#16).zeroExtend 64)) 2#5
        (Poly.set (V1 b).r 4#5 ((0x0005#16).zeroExtend 64) 2#5 - (0x200#12).zeroExtend 64) j = (V b).r j :=
    fun j h1 h2 h3 => by rw [Poly.set_ne _ _ h3, Poly.set_ne _ _ h2, V1r, setW_oth _ _ h1]
  have r2 : Poly.set (V1 b).r 4#5 ((0x0005#16).zeroExtend 64) 2#5 = (V b).r 2#5 := by
    rw [Poly.set_ne _ _ (by decide), V1r, setW_oth _ _ (by decide)]
  have vhi : ∀ j : BitVec 5, 24 ≤ j.toNat → vrun (MI.vops mv22) (V1 b).v j = (V b).v j := fun j hj => by
    rw [mv22_v, V1v]
    have : (j = 22#5) = False := eq_false (fun e => by subst e; simp at hj)
    show vupd (vrun (MI.vops head5) (V b).v) 22#5 _ j = _
    simp only [vupd, this, if_false]
    exact head5_hi _ j hj
  have e0 : F - 128#64 = F - 128#64 + BitVec.ofNat 64 0 := by simp
  have rdA : ∀ x, x ∈ [0, 16, 32] → (m2 b).read128 (F - 128#64 + BitVec.ofNat 64 x) = (V b).m.read128 (F - 128#64 + BitVec.ofNat 64 x) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [hm2, hm1]; simp only []
    rw [g128 X hlo _ 80 x _ (by omega) (by omega) (by omega), g128 X hlo _ 64 x _ (by omega) (by omega) (by omega),
      g128 X hlo _ 48 x _ (by omega) (by omega) (by omega)]
  have rA : (m2 b).read128 (F - 128#64) = (V b).v 24#5 := by
    rw [e0, rdA 0 (by simp), ← e0]; exact h.s0
  have rB : (m2 b).read128 (F - 128#64 + 16#64) = (V b).v 25#5 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, rdA 16 (by simp)]; exact h.s1
  have rC : (m2 b).read128 (F - 128#64 + 32#64) = (V b).v 26#5 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, rdA 32 (by simp)]; exact h.s2
  have v27 : (V1 b).v 27#5 = (V b).v 27#5 := by rw [V1v]; exact head5_hi _ _ (by decide)
  have v28 : (V1 b).v 28#5 = (V b).v 28#5 := by rw [V1v]; exact head5_hi _ _ (by decide)
  have v29 : (V1 b).v 29#5 = (V b).v 29#5 := by rw [V1v]; exact head5_hi _ _ (by decide)
  have rD : ∀ t, t < 3 → (m2 b).read128 (F - 128#64 + BitVec.ofNat 64 (48 + 16 * t)) =
      (V b).v (BitVec.ofNat 5 (27 + t)) := by
    intro t ht
    rw [hm2, hm1]; simp only []
    obtain _|_|_|t := t
    · rw [g128 X hlo _ 80 _ _ (by omega) (by omega) (by omega), g128 X hlo _ 64 _ _ (by omega) (by omega) (by omega),
        rd128_w128, v27]
    · rw [g128 X hlo _ 80 _ _ (by omega) (by omega) (by omega), rd128_w128, v28]
    · rw [rd128_w128, v29]
    · omega
  refine ⟨⟨sh_stk X b h.sh ((W2 b).mono fun _ h => lb_lo5 h), ?_, ?_, h.ge, ?_, ?_, ?_, ?_, ?_, fun q hq => ?_,
    fun t ht => ?_, ?_, ?_, fun q hq => ?_⟩, ?_, ?_, ?_⟩
  · dsimp only; rw [rr _ (by decide) (by decide) (by decide)]; exact h.x0
  · dsimp only; rw [rr _ (by decide) (by decide) (by decide)]; exact h.x1
  · dsimp only; rw [Poly.set_same, r2, h.x2]
  · dsimp only; rw [r2, h.x2]
  · dsimp only; rw [rr _ (by decide) (by decide) (by decide)]; exact h.x29
  · dsimp only; rw [rr _ (by decide) (by decide) (by decide)]; exact h.r31
  · show (V1 b).sp = _; rw [(V1m b).2.1]; exact h.sp
  · have hj := sreg_ok _ (List.getElem_mem (show q < sreg.length by simp [sreg]; omega))
    dsimp only
    rw [rr _ hj.1 hj.2.1 hj.2.2]; exact h.st q hq
  · show rows ((m2 b).read128 _) ((m2 b).read128 _) ((m2 b).read128 _) ((m2 b).read128 _) = _
    rw [rA, rB, rC, rD t ht]; exact h.d t (by omega)
  · show rows ((m2 b).read128 _) ((m2 b).read128 _) ((m2 b).read128 _) (vrun (MI.vops mv22) (V1 b).v 30#5) = _
    rw [rA, rB, rC, vhi _ (by decide), show i + 5 = i + 2 + 3 by omega]; exact h.d 3 (by omega)
  · show vrun (MI.vops mv22) (V1 b).v 31#5 = _
    rw [vhi _ (by decide)]; exact h.one
  · show (m2 b).read64 _ = _
    rw [hm2, hm1]; simp only []
    rw [g64 X hlo _ 80 q _ (by omega) hq, g64 X hlo _ 64 q _ (by omega) hq, g64 X hlo _ 48 q _ (by omega) hq]
    exact h.dsv q hq
  · dsimp only
    simp (config := { decide := true }) only [Poly.set, if_true, if_false]
  · dsimp only
    simp (config := { decide := true }) only [nv, nvec, Poly.set, if_false]
    have := setW_nv (V b) _ (initState_len _ _ _) h.st
    rw [← V1r] at this
    simpa only [nv, nvec] using this
  · intro a ha
    have HE := head5_eval (V b).v
    have ev : vrun (MI.vops mv22) (V1 b).v = vrun (MI.vops head5 ++ MI.vops mv22) (V b).v := by
      rw [V1v]; simp only [vrun, List.foldl_append]
    show th (vrun (MI.vops mv22) (V1 b).v) a = _
    rw [ev, iter_zero']
    simp only [TH, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [HE.1]; exact h.d 0 (by omega)
    · rw [HE.2.1]; exact h.d 1 (by omega)
    · rw [HE.2.2.1]; exact h.d 2 (by omega)
    · rw [HE.2.2.2.1]; exact h.d 3 (by omega)
    · rw [HE.2.2.2.2.1, h.one, rows_add4 (h.d 0 (by omega)), ctr_add]
    · rw [HE.2.2.2.2.2.1, h.one, rows_add4 (h.d 1 (by omega)), ctr_add]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinA0
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the end of a 512-byte pass, part A: the invariant at `0x100a9f4` and helpers

The scalar block `i + 1` finished and its input loaded; the rows `A, B, C, D` reloaded from the
stack and added to the six NEON threads.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem finA_ok : finA.all MI.ok = true := by decide +kernel
theorem finB_ok : finB.all MI.ok = true := by decide +kernel
theorem finC_ok : finC.all MI.ok = true := by decide +kernel
theorem finD_ok : finD.all MI.ok = true := by decide +kernel
theorem finE_ok : finE.all MI.ok = true := by decide +kernel
theorem finA_s : MI.sops finA = [.addLsr 8#5 8#5 23#5, .add32 9#5 9#5 24#5, .addLsr 10#5 10#5 24#5,
    .add32 11#5 11#5 25#5, .addLsr 12#5 12#5 25#5, .add32 13#5 13#5 26#5, .addLsr 14#5 14#5 26#5,
    .add32 15#5 15#5 27#5, .addLsr 16#5 16#5 27#5, .add32 17#5 17#5 28#5, .addLsr 19#5 19#5 28#5,
    .add32 20#5 20#5 30#5, .addLsr 21#5 21#5 30#5, .addLsl 5#5 5#5 6#5, .addLsl 7#5 7#5 8#5] := rfl
theorem finB_s : MI.sops finB = [.addLsl 9#5 9#5 10#5, .addLsl 11#5 11#5 12#5] := rfl
theorem finC_s : MI.sops finC = [.addLsl 13#5 13#5 14#5, .addLsl 15#5 15#5 16#5] := rfl
theorem finD_s : MI.sops finD = [.addLsl 17#5 17#5 19#5, .addLsl 20#5 20#5 21#5] := rfl
theorem finE_s : MI.sops finE = [.addi 1#5 1#5 0x040#12] := rfl
theorem finA_v : MI.vops finA = [.add 0 0 24, .add 4 4 24, .add 8 8 24, .add 12 12 24, .add 16 16 24,
    .add 20 20 24, .add 2 2 26, .add 6 6 26, .add 10 10 26, .add 14 14 26, .add 18 18 26, .add 22 22 26,
    .add 19 19 31, .add 23 23 31, .add 3 3 27] := by decide +kernel
theorem finB_v : MI.vops finB = [.add 7 7 28, .add 11 11 29, .add 15 15 30] := by decide +kernel
theorem finC_v : MI.vops finC = [.add 19 19 27, .add 23 23 28, .add 1 1 25] := by decide +kernel
theorem finD_v : MI.vops finD = [.add 5 5 25, .add 9 9 25, .add 13 13 25] := by decide +kernel
theorem finE_v : MI.vops finE = [.add 17 17 25, .add 21 21 25] := by decide +kernel

theorem vadd_comm (x y : BitVec 128) : vadd x y = vadd y x := by
  simp only [vadd, BitVec.add_comm]

theorem vadd_assoc (x y z : BitVec 128) : vadd (vadd x y) z = vadd x (vadd y z) := by
  simp only [vadd, ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3, BitVec.add_assoc]

theorem add40 (x : BitVec 64) (a : Nat) :
    x + BitVec.ofNat 64 a + (0x040#12).zeroExtend 64 = x + BitVec.ofNat 64 (a + 64) := by
  rw [show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl, Cx.fadd_q809l]

theorem th_ks' (v : BitVec 5 → BitVec 128) (a0 a1 a2 a3 : BitVec 5) (A B C D : BitVec 128) {K N : List (BitVec 8)}
    {c : BitVec 32} (ht : rows (v a0) (v a1) (v a2) (v a3) = Q772.iter 10 (initState K c N))
    (hr : rows A B C D = initState K c N) :
    rows (vadd (v a0) A) (vadd (v a1) B) (vadd (v a2) C) (vadd (v a3) D) = ks K N c := by
  rw [rows_vadd, ht, hr]; rfl

theorem sreg_ne1 : ∀ j ∈ sreg, j ≠ 1#5 := by decide

theorem rows_add4' {A B C D : BitVec 128} {K N : List (BitVec 8)} {ctr : BitVec 32} {a b : Nat}
    (h : rows A B C D = initState K (ctr + BitVec.ofNat 32 a) N) (hb : b = a + 4) :
    rows A B C (vadd D (P4 4#32 0#32 0#32 0#32)) = initState K (ctr + BitVec.ofNat 32 b) N := by
  rw [rows_add4 h, hb, BitVec.add_assoc, BitVec.ofNat_add]

theorem F5a_of {E0 : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
    {ctr : BitVec 32} {i : Nat} {V W : Vw}
    (hV : A5 E0 F lo out inp n key nonce P ctr i (i + 1) 10 V)
    (hm : W.m = V.m) (hsp : W.sp = V.sp) (hps : W.ps = V.ps)
    (hr : ∀ j : BitVec 5, j ∉ wregs → j ≠ 1#5 → W.r j = V.r j)
    (h1 : W.r 1#5 = V.r 1#5 + (0x040#12).zeroExtend 64)
    (hk : ∀ q (h : q < 8), W.r (kra[q]'(by simp [kra]; omega)) = sw (ks key nonce (ctr + BitVec.ofNat 32 (i + 1))) q)
    (hi : ∀ q (h : q < 8), W.r (krb[q]'(by simp [krb]; omega)) =
      V.m.read64 (adr (inp + BitVec.ofNat 64 (64 * (i + 1))) q))
    (ht : ∀ a ∈ TH, th W.v a = ks key nonce (ctr + BitVec.ofNat 32 (i + 2 + a / 4)))
    (h28 : W.v 28#5 = V.m.read128 (F - 128#64 + BitVec.ofNat 64 64))
    (h29 : W.v 29#5 = V.m.read128 (F - 128#64 + BitVec.ofNat 64 80))
    (h30 : W.v 30#5 = V.v 30#5) (h31 : W.v 31#5 = V.v 31#5) :
    F5a E0 F lo out inp n key nonce P ctr i W := by
  have c := hV.c5
  refine ⟨by rw [hm]; exact c.sh, c.ge, by rw [hr _ (by decide) (by decide)]; exact c.x0, ?_,
    by rw [hr _ (by decide) (by decide)]; exact c.x2, by rw [hps]; exact c.ps,
    by rw [hr _ (by decide) (by decide)]; exact c.x29, by rw [hr _ (by decide) (by decide)]; exact c.r31,
    by rw [hsp]; exact c.sp, fun q hq => ?_, hk, by rw [hm]; exact hi, ht, by rw [hm]; exact c.sd,
    by rw [hm]; exact h28, by rw [hm]; exact h29, by rw [hm, h30]; exact c.d30, by rw [h31]; exact c.one,
    by rw [hm]; exact c.dsv⟩
  · rw [h1, c.x1, add40, show 64 * (i + 1) + 64 = 64 * (i + 2) by omega]
  · have hj := sreg_ok _ (List.getElem_mem (show q < sreg.length by simp [sreg]; omega))
    rw [hr _ hj.1 (sreg_ne1 _ (List.getElem_mem (show q < sreg.length by simp [sreg]; omega)))]
    exact c.st q hq

/-! Pointwise evaluation of vector-op runs, for `simp` as pre-lemmas (no unfolding of whole functions). -/
theorem vupd_at (v : BitVec 5 → BitVec 128) (d : BitVec 5) (x : BitVec 128) (j : BitVec 5) :
    vupd v d x j = if j = d then x else v j := rfl

/-! The vector part of `0x100a924 .. 0x100a9f0` on an abstract register file. -/
theorem finV_t0 (f : BitVec 5 → BitVec 128) : th (finV f) 0 =
    rows (vadd (f 0#5) (f 24#5)) (vadd (f 1#5) (f 25#5)) (vadd (f 2#5) (f 26#5)) (vadd (f 3#5) (f 27#5)) := rfl
theorem finV_t4 (f : BitVec 5 → BitVec 128) : th (finV f) 4 =
    rows (vadd (f 4#5) (f 24#5)) (vadd (f 5#5) (f 25#5)) (vadd (f 6#5) (f 26#5)) (vadd (f 7#5) (f 28#5)) := rfl
theorem finV_t8 (f : BitVec 5 → BitVec 128) : th (finV f) 8 =
    rows (vadd (f 8#5) (f 24#5)) (vadd (f 9#5) (f 25#5)) (vadd (f 10#5) (f 26#5)) (vadd (f 11#5) (f 29#5)) := rfl
theorem finV_t12 (f : BitVec 5 → BitVec 128) : th (finV f) 12 =
    rows (vadd (f 12#5) (f 24#5)) (vadd (f 13#5) (f 25#5)) (vadd (f 14#5) (f 26#5)) (vadd (f 15#5) (f 30#5)) :=
  rfl
theorem finV_t16 (f : BitVec 5 → BitVec 128) : th (finV f) 16 =
    rows (vadd (f 16#5) (f 24#5)) (vadd (f 17#5) (f 25#5)) (vadd (f 18#5) (f 26#5))
      (vadd (vadd (f 19#5) (f 31#5)) (f 27#5)) := rfl
theorem finV_t20 (f : BitVec 5 → BitVec 128) : th (finV f) 20 =
    rows (vadd (f 20#5) (f 24#5)) (vadd (f 21#5) (f 25#5)) (vadd (f 22#5) (f 26#5))
      (vadd (vadd (f 23#5) (f 31#5)) (f 28#5)) := rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinA512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the end of a 512-byte pass, part A (`0x100a90c .. 0x100a9f0`)

The scalar block `i + 1` finished and its input loaded; the rows `A, B, C, D` reloaded from the
stack and added to the six NEON threads.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}
section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 8000000 in
theorem finA512 (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, A5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (i + 1) 10 (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, F5a (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x100a9f4#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x100a90c#64) Q := by
  have hR := X.hR
  have hc : ∀ b, Code (V b).m := fun b => X.code' (hV b).c5.sh.frm.w
  have w0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (V b).m := fun b => (hV b).c5.sh.frm.w
  have hge : 512 ≤ n - 64 * i := (hV false).c5.ge
  have G16 : ∀ b c, c + 16 ≤ 288 → (V b).m.canRead (F - 128#64 + BitVec.ofNat 64 c) 16 = true :=
    fun b c hc => canRead_rwN_q809l (grw_q809l X hlo b (w0 b) c 16 hc)
  obtain ⟨I, hI⟩ : ∃ I, I = inp + BitVec.ofNat 64 (64 * (i + 1)) := ⟨_, rfl⟩
  have RDI : ∀ b j, j < 8 → (V b).m.canRead (adr I j) 8 = true := fun b j hj => by
    rw [adr_eq _ _ hj]
    refine canRead_of 8 _ (fun c hc => ?_)
    rw [hI, Cx.fadd_q809l, Cx.fadd_q809l]
    refine readable_congr ((w0 b).perm _) ((w0 b).vm _) (X.rdi b _ ?_)
    show inp.toNat ≤ _ ∧ _ < inp.toNat + n
    rw [toNat_add_of_q809l _ _ (by have := X.inn; omega)]; omega
  have x1 : ∀ b, (V b).r 1#5 = I := fun b => by rw [hI]; exact (hV b).c5.x1
  suffices H : ∀ Y : Bool → Vw, (∀ b, (Y b).m = (V b).m ∧ (Y b).sp = (V b).sp ∧ (Y b).ps = (V b).ps ∧
      (Y b).r = ([Op.add32 5#5 5#5 22#5, .addLsr 6#5 6#5 22#5, .add32 7#5 7#5 23#5].foldl
        (fun V op => op.f V) (V b)).r ∧
      (Y b).v = vupd (vupd (vupd (vupd (vupd (vupd (V b).v 24#5 ((V b).m.read128 (F - 128#64))) 25#5
        ((V b).m.read128 (F - 128#64 + 16#64))) 26#5 ((V b).m.read128 (F - 128#64 + 32#64))) 27#5
        ((V b).m.read128 (F - 128#64 + 32#64 + 16#64))) 28#5 ((V b).m.read128 (F - 128#64 + 64#64))) 29#5
        ((V b).m.read128 (F - 128#64 + 64#64 + 16#64))) →
      Reach k E (fun b => mk (E b) (Y b) 0x100a924#64) Q by
    -- add w5, w5, w22
    refine kops hR [.add32 5#5 5#5 22#5] rfl 0x990c 0x100a90c#64 (dec_ops _ _ (by decide +kernel)) (by decide)
      (by decide) (by decide) hc (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    -- ldp q24, q25, [sp]
    refine kldpQ hR 0x100a910#64 0x100a914#64 0x9910 24#5 25#5 0#64 (F - 128#64) (by decide +kernel) hc (raN.at_q809l _)
      (fun b => by show ((V b).sp &&& _) = _; rw [(hV b).c5.sp]; exact gal_q809l X hlo)
      (fun b => by show (V b).sp + _ = _; rw [(hV b).c5.sp]; exact BitVec.add_zero _)
      (fun b => by have := G16 b 0 (by omega); rwa [BitVec.add_zero] at this)
      (fun b => G16 b 16 (by omega)) ?_
    refine kops hR [.addLsr 6#5 6#5 22#5] rfl 0x9914 0x100a914#64 (dec_ops _ _ (by decide +kernel)) (by decide)
      (by decide) (by decide) hc (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    -- ldp q26, q27, [sp, #0x20]
    refine kldpQ hR 0x100a918#64 0x100a91c#64 0x9918 26#5 27#5 0x20#64 (F - 128#64 + 32#64) (by decide +kernel) hc
      (raN.at_q809l _)
      (fun b => by show ((V b).sp &&& _) = _; rw [(hV b).c5.sp]; exact gal_q809l X hlo)
      (fun b => by show (V b).sp + _ = _; rw [(hV b).c5.sp])
      (fun b => G16 b 32 (by omega))
      (fun b => by rw [gadd_q809l 32 16]; refine G16 b _ ?_; omega) ?_
    refine kops hR [.add32 7#5 7#5 23#5] rfl 0x991c 0x100a91c#64 (dec_ops _ _ (by decide +kernel)) (by decide)
      (by decide) (by decide) hc (raN.seg_q809l _ 1 (by decide) (by decide)) ?_ (fun op _ => op_sp_m op)
    simp only [List.foldl, Op.f]
    -- ldp q28, q29, [sp, #0x40]
    refine kldpQ hR 0x100a920#64 0x100a924#64 0x9920 28#5 29#5 0x40#64 (F - 128#64 + 64#64) (by decide +kernel) hc
      (raN.at_q809l _)
      (fun b => by show ((V b).sp &&& _) = _; rw [(hV b).c5.sp]; exact gal_q809l X hlo)
      (fun b => by show (V b).sp + _ = _; rw [(hV b).c5.sp])
      (fun b => G16 b 64 (by omega))
      (fun b => by rw [gadd_q809l 64 16]; refine G16 b _ ?_; omega) ?_
    exact H _ (fun b => ⟨rfl, rfl, rfl, rfl, rfl⟩)
  intro Y hY
  have hYm : ∀ b, (Y b).m = (V b).m := fun b => (hY b).1
  have hYr : ∀ b, (Y b).r = ([Op.add32 5#5 5#5 22#5, .addLsr 6#5 6#5 22#5, .add32 7#5 7#5 23#5].foldl
      (fun V op => op.f V) (V b)).r := fun b => (hY b).2.2.2.1
  have hYv := fun b => (hY b).2.2.2.2
  have hcY : ∀ b, Code (Y b).m := fun b => by rw [hYm]; exact hc b
  have x1Y : ∀ b, (Y b).r 1#5 = I := fun b => by
    rw [hYr]
    simp (config := { decide := true }) only [List.foldl, Op.f, setR_r, Poly.set, if_false, ↓reduceIte]
    exact x1 b
  have RDIY : ∀ b j, j < 8 → (Y b).m.canRead (adr I j) 8 = true := fun b j hj => by rw [hYm]; exact RDI b j hj
  -- the final additions
  refine kmi_q809l hR finA finA_ok 0x9924 0x100a924#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hcY (raN.seg_q809l _ 30 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, finA_v]
  simp only [finA_s, List.foldl, Op.f]
  refine kldpX hR 0x100a99c#64 0x100a9a0#64 0x999c 6#5 8#5 1#5 0#64 (adr I 0)
    (fun b => (Y b).m.read64 (adr I 0)) (fun b => (Y b).m.read64 (adr I 1)) (by decide +kernel)
    hcY (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, if_true, if_false]; rw [x1Y b]; exact BitVec.add_zero _)
    (fun b => RDIY b 0 (by omega)) (fun b => RDIY b 1 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kmi_q809l hR finB finB_ok 0x99a0 0x100a9a0#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hcY (raN.seg_q809l _ 5 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, finB_v]
  simp only [finB_s, List.foldl, Op.f]
  refine kldpX hR 0x100a9b4#64 0x100a9b8#64 0x99b4 10#5 12#5 1#5 0x10#64 (adr I 2)
    (fun b => (Y b).m.read64 (adr I 2)) (fun b => (Y b).m.read64 (adr I 3)) (by decide +kernel)
    hcY (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, if_true, if_false]; rw [x1Y b]; rfl)
    (fun b => RDIY b 2 (by omega)) (fun b => RDIY b 3 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kmi_q809l hR finC finC_ok 0x99b8 0x100a9b8#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hcY (raN.seg_q809l _ 5 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, finC_v]
  simp only [finC_s, List.foldl, Op.f]
  refine kldpX hR 0x100a9cc#64 0x100a9d0#64 0x99cc 14#5 16#5 1#5 0x20#64 (adr I 4)
    (fun b => (Y b).m.read64 (adr I 4)) (fun b => (Y b).m.read64 (adr I 5)) (by decide +kernel)
    hcY (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, if_true, if_false]; rw [x1Y b]; rfl)
    (fun b => RDIY b 4 (by omega)) (fun b => RDIY b 5 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kmi_q809l hR finD finD_ok 0x99d0 0x100a9d0#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hcY (raN.seg_q809l _ 5 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, finD_v]
  simp only [finD_s, List.foldl, Op.f]
  refine kldpX hR 0x100a9e4#64 0x100a9e8#64 0x99e4 19#5 21#5 1#5 0x30#64 (adr I 6)
    (fun b => (Y b).m.read64 (adr I 6)) (fun b => (Y b).m.read64 (adr I 7)) (by decide +kernel)
    hcY (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, if_true, if_false]; rw [x1Y b]; rfl)
    (fun b => RDIY b 6 (by omega)) (fun b => RDIY b 7 (by omega)) (fun b => rfl) (fun b => rfl) ?_
  refine kmi_q809l hR finE finE_ok 0x99e8 0x100a9e8#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hcY (raN.seg_q809l _ 3 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, finE_v]
  simp only [finE_s, List.foldl, Op.f]
  have S16 : ∀ b, (initState (key b) (ctr + BitVec.ofNat 32 (i + 1)) (nonce b)).length = 16 :=
    fun b => initState_len _ _ _
  have KSv : ∀ b (j1 j2 j3 : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j1 →
      krb[q]'(by simp [krb]; omega) = j2 → sreg[q]'(by simp [sreg]; omega) = j3 → j2 ∈ wregs →
      zx (lo32 ((V b).r j1) + lo32 ((V b).r j3)) + (((V b).r j2 + ((V b).r j3 >>> 32)) <<< 32) =
        sw (ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 1))) q := by
    intro b j1 j2 j3 q hq e1 e2 e3 hw
    subst e1 e2 e3
    have e : ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 1)) =
        List.zipWith (· + ·) (nv (V b).r) (initState (key b) (ctr + BitVec.ofNat 32 (i + 1)) (nonce b)) := by
      rw [(hV b).nv]; rfl
    rw [e, ks_regs _ _ (by simp [nv, nvec]) (S16 b) q hq]
    have zt : ∀ j ∈ wregs, (V b).r j = zx (lo32 ((V b).r j)) := (hV b).zx
    obtain _|_|_|_|_|_|_|_|q := q
    all_goals first
      | omega
      | exact ks_q _ _ _ _ _ _ _ rfl (zt _ hw) ((hV b).c5.st _ (by omega))
  refine cont _ (fun b => F5a_of (hV b) (hY b).1 (hY b).2.1 (hY b).2.2.1 (fun j h1 h2 => ?_) ?_ (fun q hq => ?_) (fun q hq => ?_)
    (fun a ha => ?_) ?_ ?_ ?_ ?_)
  · simp only [wregs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
    simp only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
      h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h2,
      if_false, hYr b]
  · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte]
  · rcases q with _|_|_|_|_|_|_|_|q
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 5#5 6#5 22#5 0 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 7#5 8#5 23#5 1 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 9#5 10#5 24#5 2 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 11#5 12#5 25#5 3 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 13#5 14#5 26#5 4 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 15#5 16#5 27#5 5 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 17#5 19#5 28#5 6 (by omega) rfl rfl rfl (by decide)
    · simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
        kra, List.getElem_cons_zero, List.getElem_cons_succ]
      exact KSv b 20#5 21#5 30#5 7 (by omega) rfl rfl rfl (by decide)
    · omega
  · subst hI
    rcases q with _|_|_|_|_|_|_|_|q
    rotate_left 8
    · omega
    all_goals
      simp (config := { decide := true }) only [setR_r, setVr_r, Poly.set, List.foldl, Op.f, if_true, if_false, hYr b, hYm b, hYv b, setR_m, setVr_m, ↓reduceIte,
          krb, List.getElem_cons_zero, List.getElem_cons_succ]
  · have hA : (V b).m.read128 (F - 128#64 + 16#64) = (V b).m.read128 (F - 128#64 + 16#64) := rfl
    have s0 : rows ((V b).m.read128 (F - 128#64)) ((V b).m.read128 (F - 128#64 + 16#64))
        ((V b).m.read128 (F - 128#64 + 32#64)) ((V b).m.read128 (F - 128#64 + BitVec.ofNat 64 48)) =
        initState (key b) (ctr + BitVec.ofNat 32 (i + 2 + 0)) (nonce b) := (hV b).c5.sd 0 (by omega)
    have s1 : rows ((V b).m.read128 (F - 128#64)) ((V b).m.read128 (F - 128#64 + 16#64))
        ((V b).m.read128 (F - 128#64 + 32#64)) ((V b).m.read128 (F - 128#64 + BitVec.ofNat 64 64)) =
        initState (key b) (ctr + BitVec.ofNat 32 (i + 2 + 1)) (nonce b) := (hV b).c5.sd 1 (by omega)
    have s2 : rows ((V b).m.read128 (F - 128#64)) ((V b).m.read128 (F - 128#64 + 16#64))
        ((V b).m.read128 (F - 128#64 + 32#64)) ((V b).m.read128 (F - 128#64 + BitVec.ofNat 64 80)) =
        initState (key b) (ctr + BitVec.ofNat 32 (i + 2 + 2)) (nonce b) := (hV b).c5.sd 2 (by omega)
    have s3 := (hV b).c5.d30
    have one := (hV b).c5.one
    have tt := (hV b).t
    simp only [TH, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · have t0 : rows ((V b).v 0#5) ((V b).v 1#5) ((V b).v 2#5) ((V b).v 3#5) = _ := tt 0 (by simp [TH])
      refine (finV_t0 _).trans ?_
      simp only [setR_v, hYv b]
      simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
      exact th_ks' (ht := t0) (hr := s0)
    · have t0 : rows ((V b).v 4#5) ((V b).v 5#5) ((V b).v 6#5) ((V b).v 7#5) = _ := tt 4 (by simp [TH])
      refine (finV_t4 _).trans ?_
      simp only [setR_v, hYv b]
      simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
      exact th_ks' (ht := t0) (hr := s1)
    · have t0 : rows ((V b).v 8#5) ((V b).v 9#5) ((V b).v 10#5) ((V b).v 11#5) = _ := tt 8 (by simp [TH])
      refine (finV_t8 _).trans ?_
      simp only [setR_v, hYv b]
      simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
      exact th_ks' (ht := t0) (hr := s2)
    · have t0 : rows ((V b).v 12#5) ((V b).v 13#5) ((V b).v 14#5) ((V b).v 15#5) = _ := tt 12 (by simp [TH])
      refine (finV_t12 _).trans ?_
      simp only [setR_v, hYv b]
      simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
      exact th_ks' (ht := t0) (hr := (by rw [show i + 2 + 12 / 4 = i + 5 by omega]; exact s3))
    · have t0 : rows ((V b).v 16#5) ((V b).v 17#5) ((V b).v 18#5) ((V b).v 19#5) = _ := tt 16 (by simp [TH])
      refine (finV_t16 _).trans ?_
      simp only [setR_v, hYv b]
      simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
      rw [vadd_assoc, vadd_comm ((V b).v 31#5), one]
      exact th_ks' (ht := t0) (hr := rows_add4' s0 (by omega))
    · have t0 : rows ((V b).v 20#5) ((V b).v 21#5) ((V b).v 22#5) ((V b).v 23#5) = _ := tt 20 (by simp [TH])
      refine (finV_t20 _).trans ?_
      simp only [setR_v, hYv b]
      simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
      rw [vadd_assoc, vadd_comm ((V b).v 31#5), one]
      exact th_ks' (ht := t0) (hr := rows_add4' s1 (by omega))
  · show (Y b).v 28#5 = _
    simp only [hYv b]
    simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
  · show (Y b).v 29#5 = _
    simp only [hYv b]
    simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
  · show (Y b).v 30#5 = _
    simp only [hYv b]
    simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]
  · show (Y b).v 31#5 = _
    simp only [hYv b]
    simp (config := { decide := true }) only [↓vupd_at, ↓reduceIte, gadd_q809l, Nat.reduceAdd]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinB512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the end of a 512-byte pass, part B (`0x100a9f4 .. 0x100aa40`)

Input blocks `i + 2` and `i + 3` loaded; the scalar block `i + 1` xored and stored; the first NEON
block `i + 2` xored into `v0..v3`; the counter `x28` stepped by 7.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem eorF_ok : eorF.all MI.ok = true := by decide +kernel
theorem eorF_s : MI.sops eorF = [.eor64 5#5 5#5 6#5, .eor64 7#5 7#5 8#5, .eor64 9#5 9#5 10#5,
    .eor64 11#5 11#5 12#5, .eor64 13#5 13#5 14#5, .eor64 15#5 15#5 16#5, .eor64 17#5 17#5 19#5,
    .eor64 20#5 20#5 21#5] := rfl
theorem eorF_v : MI.vops eorF = [.eor 0 0 24, .eor 1 1 25, .eor 2 2 26, .eor 3 3 27] := by decide +kernel

theorem ldv24 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 24#5 ea v = vupd (vupd (vupd (vupd v 24#5 (m.read128 ea)) 25#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      26#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      27#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 4000000 in
theorem finB512 (X : Cx E F lo out inp n) (raN : RaOutN E)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, F5a (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b))
    (cont : ∀ U : Bool → Vw, (∀ b, F5b out inp (key b) (nonce b) ctr i (V b) (U b)) →
      Reach k E (fun b => mk (E b) (U b) 0x100aa44#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x100a9f4#64) Q := by
  have hR := X.hR
  have hge : 512 ≤ n - 64 * i := (hV false).ge
  have w0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (V b).m := fun b => (hV b).sh.frm.w
  have hc : ∀ b, Code (V b).m := fun b => X.code' (w0 b)
  obtain ⟨O, hO⟩ : ∃ O, O = out + BitVec.ofNat 64 (64 * (i + 1)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Bool → Nat → BitVec 64, D = fun b => dI (key b) (nonce b) ctr (i + 1) (V b).m inp :=
    ⟨_, rfl⟩
  have RWO : ∀ b j, j < 8 → RwN (V b).m (adr O j) 8 := fun b j hj => by
    rw [adr_eq _ _ hj, hO, Cx.fadd_q809l]
    exact rwOut X b (w0 b) _ _ (by omega)
  have MC : ∀ b k, k ≤ 8 → Code (wpre (V b).m O (D b) k) ∧
      ∀ j, j < 8 → RwN (wpre (V b).m O (D b) k) (adr O j) 8 := by
    intro b k hk
    induction k with
    | zero => exact ⟨hc b, fun j hj => RWO b j hj⟩
    | succ k ih =>
      have ih := ih (by omega)
      exact ⟨code_write64_q809l _ ih.1 (ih.2 k (by omega)), fun j hj => rwN_write64_q809l _ _ (ih.2 j hj)⟩
  have Dd : ∀ b (j1 j2 : BitVec 5) q (hq : q < 8), kra[q]'(by simp [kra]; omega) = j1 →
      krb[q]'(by simp [krb]; omega) = j2 → (V b).r j1 ^^^ (V b).r j2 = D b q :=
    fun b j1 j2 q hq e1 e2 => by
      subst e1 e2
      rw [(hV b).kq q hq, (hV b).iq q hq, hD]; rfl
  have x0 : ∀ b, (V b).r 0#5 = O := fun b => by rw [(hV b).x0, hO]
  -- ld1 {v24-v27}, [x1], #64 (block i + 2)
  refine kld1 hR 0x100a9f4#64 0x100a9f8#64 0x99f4 0#2 4 1#5 24#5 true (inp + BitVec.ofNat 64 (64 * (i + 2)))
    (by decide +kernel) hc (raN.at_q809l _) rfl (fun b => (hV b).x1)
    (fun b => rdIn X b (w0 b) _ _ (by omega)) ?_
  refine kmi_q809l hR eorF eorF_ok 0x99f8 0x100a9f8#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) hc (raN.seg_q809l _ 12 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorF_v]
  simp only [eorF_s, List.foldl, Op.f]
  -- ld1 {v24-v27}, [x1], #64 (block i + 3)
  refine kld1 hR 0x100aa28#64 0x100aa2c#64 0x9a28 0#2 4 1#5 24#5 true (inp + BitVec.ofNat 64 (64 * (i + 3)))
    (by decide +kernel) hc (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => rdIn X b (w0 b) _ _ (by omega)) ?_
  refine kstpX hR 0x100aa2c#64 0x100aa30#64 0x9a2c 5#5 7#5 0#5 0#64 (adr O 0)
    (fun b => D b 0) (fun b => D b 1) (fun b => wpre (V b).m O (D b) 2) (by decide +kernel) hc (raN.at_q809l _)
    rfl rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      rw [x0 b]; exact BitVec.add_zero _)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      exact Dd b 5#5 6#5 0 (by omega) rfl rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, Poly.set, if_true, if_false]
      exact Dd b 7#5 8#5 1 (by omega) rfl rfl)
    (fun b => (MC b 0 (by omega)).2 0 (by omega)) (fun b => (MC b 0 (by omega)).2 1 (by omega)) (fun b => rfl) ?_
  refine kmi_q809l hR [.s (.addi 28#5 28#5 0x007#12)] rfl 0x9a30 0x100aa30#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => (MC b 2 (by omega)).1) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, Op.f]
  refine kstpX hR 0x100aa34#64 0x100aa38#64 0x9a34 9#5 11#5 0#5 0x10#64 (adr O 2)
    (fun b => D b 2) (fun b => D b 3) (fun b => wpre (V b).m O (D b) 4) (by decide +kernel)
    (fun b => (MC b 2 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      rw [x0 b]; rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact Dd b 9#5 10#5 2 (by omega) rfl rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact Dd b 11#5 12#5 3 (by omega) rfl rfl)
    (fun b => (MC b 2 (by omega)).2 2 (by omega)) (fun b => (MC b 2 (by omega)).2 3 (by omega)) (fun b => rfl) ?_
  refine kstpX hR 0x100aa38#64 0x100aa3c#64 0x9a38 13#5 15#5 0#5 0x20#64 (adr O 4)
    (fun b => D b 4) (fun b => D b 5) (fun b => wpre (V b).m O (D b) 6) (by decide +kernel)
    (fun b => (MC b 4 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      rw [x0 b]; rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact Dd b 13#5 14#5 4 (by omega) rfl rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact Dd b 15#5 16#5 5 (by omega) rfl rfl)
    (fun b => (MC b 4 (by omega)).2 4 (by omega)) (fun b => (MC b 4 (by omega)).2 5 (by omega)) (fun b => rfl) ?_
  refine kstpX hR 0x100aa3c#64 0x100aa40#64 0x9a3c 17#5 20#5 0#5 0x30#64 (adr O 6)
    (fun b => D b 6) (fun b => D b 7) (fun b => wpre (V b).m O (D b) 8) (by decide +kernel)
    (fun b => (MC b 6 (by omega)).1) (raN.at_q809l _) rfl rfl rfl
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      rw [x0 b]; rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact Dd b 17#5 19#5 6 (by omega) rfl rfl)
    (fun b => by
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
      exact Dd b 20#5 21#5 7 (by omega) rfl rfl)
    (fun b => (MC b 6 (by omega)).2 6 (by omega)) (fun b => (MC b 6 (by omega)).2 7 (by omega)) (fun b => rfl) ?_
  refine kmi_q809l hR [.s (.addi 0#5 0#5 0x040#12)] rfl 0x9a40 0x100aa40#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => (MC b 8 (by omega)).1) (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, Op.f]
  refine cont _ (fun b => ⟨?_, rfl, rfl, ?_, ?_, ?_, fun j hj => ?_, fun q hq => ?_, fun q hq => ?_,
    fun j hj => ?_⟩)
  · show wpre (V b).m O (D b) 8 = _
    rw [hD, hO]; rfl
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [x0 b, hO, addz]; congr 2
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
    rw [Cx.fadd_q809l, show 64 * (i + 3) + 4 * 16 = 64 * (i + 4) by omega]
  · simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [setR_r, setM_r, Poly.set, if_true, if_false]
  · simp (config := { decide := true }) only [setR_v, setM_v, vrun, List.foldl, VOp.f, vupd, ldv24, if_true,
      if_false]
    have k0 : rows ((V b).v 0) ((V b).v 1) ((V b).v 2) ((V b).v 3) =
        ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 2)) := (hV b).t 0 (by simp [TH])
    rw [dv_xor, dv_rows _ _ _ _ _ k0 q hq, dv_rd _ _ q hq]
  · simp (config := { decide := true }) only [setR_v, setM_v, vrun, List.foldl, VOp.f, vupd, ldv24, if_true,
      if_false]
    rw [dv_rd _ _ q hq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [setR_v, setM_v, vrun, List.foldl, VOp.f, vupd, ldv24, show (0 : BitVec 5) = 0#5 from rfl,
      show (1 : BitVec 5) = 1#5 from rfl, show (2 : BitVec 5) = 2#5 from rfl, show (3 : BitVec 5) = 3#5 from rfl,
      hj, if_false]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinC512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the end of a 512-byte pass, part C1 (`0x100aa44 .. 0x100aa60`)

NEON blocks `i + 2` and `i + 3` stored; input blocks `i + 4` and `i + 5` loaded.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem ldvA0 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 0#5 ea v = vupd (vupd (vupd (vupd v 0#5 (m.read128 ea)) 1#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      2#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      3#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl
theorem ldvA4 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 4#5 ea v = vupd (vupd (vupd (vupd v 4#5 (m.read128 ea)) 5#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      6#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      7#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl
theorem ldvA8 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 8#5 ea v = vupd (vupd (vupd (vupd v 8#5 (m.read128 ea)) 9#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      10#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      11#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl
theorem ldvA12 (v : BitVec 5 → BitVec 128) (m : Memory) (ea : BitVec 64) :
    ldv m 4 12#5 ea v = vupd (vupd (vupd (vupd v 12#5 (m.read128 ea)) 13#5 (m.read128 (ea + BitVec.ofNat 64 16)))
      14#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)))
      15#5 (m.read128 (ea + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) := rfl

theorem eorG_ok : eorG.all MI.ok = true := by decide +kernel
theorem eorG_s : MI.sops eorG = [] := rfl
theorem eorG_v : MI.vops eorG = [.eor 4 4 24, .eor 5 5 25, .eor 6 6 26, .eor 7 7 27] := by decide +kernel

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 4000000 in
theorem finC1 (X : Cx E F lo out inp n) (raN : RaOutN E)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V U : Bool → Vw)
    (hV : ∀ b, F5a (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b))
    (hU : ∀ b, F5b out inp (key b) (nonce b) ctr i (V b) (U b))
    (cont : ∀ Z : Bool → Vw, (∀ b, G5 (key b) (nonce b) ctr out inp i (U b) (Z b)) →
      Reach k E (fun b => mk (E b) (Z b) 0x100aa64#64) Q) :
    Reach k E (fun b => mk (E b) (U b) 0x100aa44#64) Q := by
  have hR := X.hR
  have hge : 512 ≤ n - 64 * i := (hV false).ge
  have S1 := fun b => (hV b).sh
  have S2 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 2)
      (shv out inp (rv (E b) F) (i + 2) (U b).m) := fun b => by
    rw [(hU b).m]; exact sh_shv X b _ (S1 b) (by omega)
  have S3 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 3)
      (shv out inp (rv (E b) F) (i + 3) (wb (key b) (nonce b) ctr out inp (i + 2) (U b).m)) :=
    fun b => sh_shv X b _ (S2 b) (by omega)
  have S4 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 4)
      (shv out inp (rv (E b) F) (i + 4)
        (wb (key b) (nonce b) ctr out inp (i + 3) (wb (key b) (nonce b) ctr out inp (i + 2) (U b).m))) :=
    fun b => sh_shv X b _ (S3 b) (by omega)
  have C2 : ∀ b, Code (U b).m := fun b => X.code' (S2 b).frm.w
  have C3 := fun b => X.code' (S3 b).frm.w
  have C4 := fun b => X.code' (S4 b).frm.w
  have E2 : ∀ b q, q < 8 → dv ((U b).v 0#5) ((U b).v 1#5) ((U b).v 2#5) ((U b).v 3#5) q =
      dI (key b) (nonce b) ctr (i + 2) (U b).m inp q := fun b q hq => by
    rw [(hU b).v1 q hq]; unfold dI; congr 1
    exact inm_read64 (m := (V b).m) (m' := (U b).m) (S1 b).inm (S2 b).inm (by omega) q hq (by omega)
  have E3 : ∀ b q, q < 8 → dv ((U b).v 4#5 ^^^ (U b).v 24#5) ((U b).v 5#5 ^^^ (U b).v 25#5)
      ((U b).v 6#5 ^^^ (U b).v 26#5) ((U b).v 7#5 ^^^ (U b).v 27#5) q =
      dI (key b) (nonce b) ctr (i + 3) (wb (key b) (nonce b) ctr out inp (i + 2) (U b).m) inp q := fun b q hq => by
    have k3 : rows ((U b).v 4#5) ((U b).v 5#5) ((U b).v 6#5) ((U b).v 7#5) =
        ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 3)) := by
      rw [(hU b).vo 4#5 (by simp), (hU b).vo 5#5 (by simp), (hU b).vo 6#5 (by simp), (hU b).vo 7#5 (by simp)]
      exact (hV b).t 4 (by simp [TH])
    rw [dv_xor, dv_rows _ _ _ _ _ k3 q hq, (hU b).v24 q hq]; unfold dI; congr 1
    exact inm_read64 (m := (V b).m) (m' := wb (key b) (nonce b) ctr out inp (i + 2) (U b).m) (S1 b).inm (S3 b).inm
      (by omega) q hq (by omega)
  -- st1 {v0-v3}, [x0], #64 (block i + 2)
  refine kst1m hR 0x100aa44#64 0x100aa48#64 0x9a44 0#5 0#5 (out + BitVec.ofNat 64 (64 * (i + 2)))
    (fun b => wb (key b) (nonce b) ctr out inp (i + 2) (U b).m)
    (by decide +kernel) C2 (raN.at_q809l _) rfl (fun b => (hU b).x0)
    (fun b => canWrite_rw_q809l (rwOut X b (S2 b).frm.w _ _ (by omega)))
    (fun b => by rw [st4_wblk]; exact wblk_congr _ _ (E2 b)) ?_
  -- ld1 {v0-v3}, [x1], #64 (block i + 4)
  refine kld1 hR 0x100aa48#64 0x100aa4c#64 0x9a48 0#2 4 1#5 0#5 true (inp + BitVec.ofNat 64 (64 * (i + 4)))
    (by decide +kernel) C3 (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_false]; exact (hU b).x1)
    (fun b => rdIn X b (S3 b).frm.w _ _ (by omega)) ?_
  refine kmi_q809l hR eorG eorG_ok 0x9a4c 0x100aa4c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C3 (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorG_s, eorG_v, List.foldl_nil]
  -- st1 {v4-v7}, [x0], #64 (block i + 3)
  refine kst1m hR 0x100aa5c#64 0x100aa60#64 0x9a5c 0#5 4#5 (out + BitVec.ofNat 64 (64 * (i + 3)))
    (fun b => wb (key b) (nonce b) ctr out inp (i + 3) (wb (key b) (nonce b) ctr out inp (i + 2) (U b).m))
    (by decide +kernel) C3 (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => canWrite_rw_q809l (rwOut X b (S3 b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk]
      unfold wb
      apply wblk_congr
      intro q hq
      have E3' := E3 b q hq
      unfold wb at E3'
      rw [← E3']
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldvA0, if_true, if_false, ↓reduceIte, BitVec.reduceAdd])
    ?_
  -- ld1 {v4-v7}, [x1], #64 (block i + 5)
  refine kld1 hR 0x100aa60#64 0x100aa64#64 0x9a60 0#2 4 1#5 4#5 true (inp + BitVec.ofNat 64 (64 * (i + 5)))
    (by decide +kernel) C4 (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => rdIn X b (S4 b).frm.w _ _ (by omega)) ?_
  refine cont _ (fun b => ⟨rfl, rfl, rfl, ?_, ?_, fun j h0 h1 => ?_, fun q hq => ?_, fun q hq => ?_, fun j hj => ?_⟩)
  · simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd]
    rw [Cx.fadd_q809l]; congr 2 <;> omega
  · simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd]
    rw [Cx.fadd_q809l]; congr 2 <;> omega
  · simp only [Poly.set, h0, h1, if_false, ↓reduceIte]
  · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldvA0, ldvA4, if_true, if_false, ↓reduceIte, BitVec.reduceAdd]
    rw [dv_rd _ _ q hq]
  · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, ldvA0, ldvA4, if_true, if_false, ↓reduceIte, BitVec.reduceAdd]
    rw [dv_rd _ _ q hq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp only [vrun, List.foldl, VOp.f, vupd, ldvA0, ldvA4, show (4 : BitVec 5) = 4#5 from rfl,
      show (5 : BitVec 5) = 5#5 from rfl, show (6 : BitVec 5) = 6#5 from rfl, show (7 : BitVec 5) = 7#5 from rfl,
      hj, if_false]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.FinD512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the end of a 512-byte pass, part C2 (`0x100aa64 .. 0x100aad4`)

NEON blocks `i + 4 .. i + 7` stored; the rows `A, B, C` and `D (i + 2)` reloaded; the four `D`
rows stepped by 8. The result is `L5 i` at the loop branch `0x100aad8`.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem pk_add7 (a b : BitVec 32) (h : a.toNat + 7 < 2 ^ 32) :
    pk a b + (7#12).zeroExtend 64 = pk (a + 7#32) b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_pk, toNat_pk, BitVec.toNat_add]
  have := b.isLt
  show (a.toNat + 2 ^ 32 * b.toNat + 7) % 2 ^ 64 = (a.toNat + 7) % 2 ^ 32 + 2 ^ 32 * b.toNat
  omega

theorem rows_add8 {A B C D : BitVec 128} {K N : List (BitVec 8)} {ctr : BitVec 32} {a b : Nat}
    (h : rows A B C D = initState K (ctr + BitVec.ofNat 32 a) N) (hb : b = a + 8) :
    rows A B C (vadd D (P4 8#32 0#32 0#32 0#32)) = initState K (ctr + BitVec.ofNat 32 b) N := by
  rw [initState_eq] at h ⊢
  simp only [rows, List.cons.injEq] at h ⊢
  rw [ln_vadd _ _ 0 (by omega), ln_vadd _ _ 1 (by omega), ln_vadd _ _ 2 (by omega), ln_vadd _ _ 3 (by omega)]
  simp only [ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3, BitVec.add_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := h
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, h14, h15, trivial⟩
  rw [h12, hb, BitVec.add_assoc, BitVec.ofNat_add]

theorem vshl_four : vshl (P4 4#32 0#32 0#32 0#32) 1 = P4 8#32 0#32 0#32 0#32 := by
  simp only [vshl, ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3]
  rfl

theorem eorH_ok : eorH.all MI.ok = true := by decide +kernel
theorem eorI_ok : eorI.all MI.ok = true := by decide +kernel
theorem eorJ_ok : eorJ.all MI.ok = true := by decide +kernel
theorem eorK_ok : eorK.all MI.ok = true := by decide +kernel
theorem eorL_ok : eorL.all MI.ok = true := by decide +kernel
theorem eorM_ok : eorM.all MI.ok = true := by decide +kernel
theorem addN_ok : addN.all MI.ok = true := by decide +kernel
theorem eorH_s : MI.sops eorH = [] := rfl
theorem eorI_s : MI.sops eorI = [] := rfl
theorem eorJ_s : MI.sops eorJ = [] := rfl
theorem eorK_s : MI.sops eorK = [] := rfl
theorem eorL_s : MI.sops eorL = [] := rfl
theorem eorM_s : MI.sops eorM = [] := rfl
theorem addN_s : MI.sops addN = [] := rfl
theorem eorH_v : MI.vops eorH = [.eor 8 8 0] := by decide +kernel
theorem eorI_v : MI.vops eorI = [.eor 9 9 1] := by decide +kernel
theorem eorJ_v : MI.vops eorJ = [.eor 10 10 2, .eor 11 11 3] := by decide +kernel
theorem eorK_v : MI.vops eorK = [.eor 12 12 4, .eor 13 13 5, .eor 14 14 6, .eor 15 15 7] := by decide +kernel
theorem eorL_v : MI.vops eorL = [.eor 16 16 8, .eor 17 17 9, .eor 18 18 10, .eor 19 19 11] := by decide +kernel
theorem eorM_v : MI.vops eorM = [.shl 0 31 1, .eor 20 20 12, .eor 21 21 13, .eor 22 22 14, .eor 23 23 15] := by
  decide +kernel
theorem addN_v : MI.vops addN = [.add 27 27 0, .add 28 28 0, .add 29 29 0, .add 30 30 0] := by decide +kernel

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem wb_rd128 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) {key nonce : List (BitVec 8)}
    {ctr : BitVec 32} (m : Memory) (j : Nat) (hj : 64 * (j + 1) ≤ n) (c : Nat) (hc : c + 16 ≤ 288) :
    (wb key nonce ctr out inp j m).read128 (F - 128#64 + BitVec.ofNat 64 c) =
      m.read128 (F - 128#64 + BitVec.ofNat 64 c) :=
  wblk_rd128 X hlo m j _ hj c hc

theorem wb_rd64 (X : Cx E F lo out inp n) {key nonce : List (BitVec 8)}
    {ctr : BitVec 32} (m : Memory) (j : Nat) (hj : 64 * (j + 1) ≤ n) (c : Nat) (hc : c + 8 ≤ 160) :
    (wb key nonce ctr out inp j m).read64 (F + BitVec.ofNat 64 c) = m.read64 (F + BitVec.ofNat 64 c) :=
  wblk_rd64 X m j _ hj c hc

set_option maxHeartbeats 8000000 in
theorem finC2 (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V U Z : Bool → Vw)
    (hV : ∀ b, F5a (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b))
    (hU : ∀ b, F5b out inp (key b) (nonce b) ctr i (V b) (U b))
    (hZ : ∀ b, G5 (key b) (nonce b) ctr out inp i (U b) (Z b))
    (cont : ∀ W : Bool → Vw, (∀ b, L5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x100aad8#64) Q) :
    Reach k E (fun b => mk (E b) (Z b) 0x100aa64#64) Q := by
  have hR := X.hR
  have hge : 512 ≤ n - 64 * i := (hV false).ge
  -- the memories
  obtain ⟨M3, hM3⟩ : ∃ M3 : Bool → Memory, M3 = fun b => wb (key b) (nonce b) ctr out inp (i + 2) (U b).m :=
    ⟨_, rfl⟩
  obtain ⟨M4, hM4⟩ : ∃ M4 : Bool → Memory, M4 = fun b => wb (key b) (nonce b) ctr out inp (i + 3) (M3 b) :=
    ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M5 : Bool → Memory, M5 = fun b => wb (key b) (nonce b) ctr out inp (i + 4) (M4 b) :=
    ⟨_, rfl⟩
  obtain ⟨M6, hM6⟩ : ∃ M6 : Bool → Memory, M6 = fun b => wb (key b) (nonce b) ctr out inp (i + 5) (M5 b) :=
    ⟨_, rfl⟩
  obtain ⟨M7, hM7⟩ : ∃ M7 : Bool → Memory, M7 = fun b => wb (key b) (nonce b) ctr out inp (i + 6) (M6 b) :=
    ⟨_, rfl⟩
  obtain ⟨M8, hM8⟩ : ∃ M8 : Bool → Memory, M8 = fun b => wb (key b) (nonce b) ctr out inp (i + 7) (M7 b) :=
    ⟨_, rfl⟩
  have Zm : ∀ b, (Z b).m = M4 b := fun b => by rw [(hZ b).m, hM4, hM3]
  have S1 := fun b => (hV b).sh
  have S2 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 2)
      (shv out inp (rv (E b) F) (i + 2) (U b).m) := fun b => by
    rw [(hU b).m]; exact sh_shv X b _ (S1 b) (by omega)
  have S3 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 3)
      (shv out inp (rv (E b) F) (i + 3) (M3 b)) := fun b => by rw [hM3]; exact sh_shv X b _ (S2 b) (by omega)
  have S4 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 4)
      (shv out inp (rv (E b) F) (i + 4) (M4 b)) := fun b => by rw [hM4]; exact sh_shv X b _ (S3 b) (by omega)
  have S5 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 5)
      (shv out inp (rv (E b) F) (i + 5) (M5 b)) := fun b => by rw [hM5]; exact sh_shv X b _ (S4 b) (by omega)
  have S6 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 6)
      (shv out inp (rv (E b) F) (i + 6) (M6 b)) := fun b => by rw [hM6]; exact sh_shv X b _ (S5 b) (by omega)
  have S7 : ∀ b, Sh (E b) F lo out inp n (key b) (nonce b) (P b) ctr (i + 7)
      (shv out inp (rv (E b) F) (i + 7) (M7 b)) := fun b => by rw [hM7]; exact sh_shv X b _ (S6 b) (by omega)
  have C4 : ∀ b, Code (Z b).m := fun b => by rw [Zm]; exact X.code' (S4 b).frm.w
  have C5 := fun b => X.code' (S5 b).frm.w
  have C6 := fun b => X.code' (S6 b).frm.w
  have C7 := fun b => X.code' (S7 b).frm.w
  have G16 : ∀ b c, c + 16 ≤ 288 → (Z b).m.canRead (F - 128#64 + BitVec.ofNat 64 c) 16 = true :=
    fun b c hc => by rw [Zm]; exact canRead_rwN_q809l (grw_q809l X hlo b (S4 b).frm.w c 16 hc)
  have Zsp : ∀ b, (Z b).sp = F - 128#64 := fun b => by rw [(hZ b).sp, (hU b).sp]; exact (hV b).sp
  -- the thread keystreams
  have vZ : ∀ b (j : BitVec 5), j ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5] →
      j ∉ [0#5, 1#5, 2#5, 3#5, 24#5, 25#5, 26#5, 27#5] → (Z b).v j = (V b).v j :=
    fun b j h1 h2 => by rw [(hZ b).vo j h1, (hU b).vo j h2]
  have k4 : ∀ b, rows ((Z b).v 8#5) ((Z b).v 9#5) ((Z b).v 10#5) ((Z b).v 11#5) =
      ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 4)) := fun b => by
    rw [vZ b 8#5 (by decide) (by decide), vZ b 9#5 (by decide) (by decide), vZ b 10#5 (by decide) (by decide),
      vZ b 11#5 (by decide) (by decide)]
    exact (hV b).t 8 (by simp [TH])
  have k5 : ∀ b, rows ((Z b).v 12#5) ((Z b).v 13#5) ((Z b).v 14#5) ((Z b).v 15#5) =
      ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 5)) := fun b => by
    rw [vZ b 12#5 (by decide) (by decide), vZ b 13#5 (by decide) (by decide), vZ b 14#5 (by decide) (by decide),
      vZ b 15#5 (by decide) (by decide)]
    exact (hV b).t 12 (by simp [TH])
  have k6 : ∀ b, rows ((Z b).v 16#5) ((Z b).v 17#5) ((Z b).v 18#5) ((Z b).v 19#5) =
      ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 6)) := fun b => by
    rw [vZ b 16#5 (by decide) (by decide), vZ b 17#5 (by decide) (by decide), vZ b 18#5 (by decide) (by decide),
      vZ b 19#5 (by decide) (by decide)]
    exact (hV b).t 16 (by simp [TH])
  have k7 : ∀ b, rows ((Z b).v 20#5) ((Z b).v 21#5) ((Z b).v 22#5) ((Z b).v 23#5) =
      ks (key b) (nonce b) (ctr + BitVec.ofNat 32 (i + 7)) := fun b => by
    rw [vZ b 20#5 (by decide) (by decide), vZ b 21#5 (by decide) (by decide), vZ b 22#5 (by decide) (by decide),
      vZ b 23#5 (by decide) (by decide)]
    exact (hV b).t 20 (by simp [TH])
  have h3 : ∀ b, wb (key b) (nonce b) ctr out inp (i + 2) (U b).m = M3 b := fun b => by rw [hM3]
  have E4 : ∀ b q, q < 8 → dv ((Z b).v 8#5 ^^^ (Z b).v 0#5) ((Z b).v 9#5 ^^^ (Z b).v 1#5)
      ((Z b).v 10#5 ^^^ (Z b).v 2#5) ((Z b).v 11#5 ^^^ (Z b).v 3#5) q =
      dI (key b) (nonce b) ctr (i + 4) (M4 b) inp q := fun b q hq => by
    rw [dv_xor, dv_rows _ _ _ _ _ (k4 b) q hq, (hZ b).v0 q hq, h3]
    unfold dI; congr 1
    exact inm_read64 (m := M3 b) (m' := M4 b) (S3 b).inm (S4 b).inm (by omega) q hq (by omega)
  have E5 : ∀ b q, q < 8 → dv ((Z b).v 12#5 ^^^ (Z b).v 4#5) ((Z b).v 13#5 ^^^ (Z b).v 5#5)
      ((Z b).v 14#5 ^^^ (Z b).v 6#5) ((Z b).v 15#5 ^^^ (Z b).v 7#5) q =
      dI (key b) (nonce b) ctr (i + 5) (M5 b) inp q := fun b q hq => by
    rw [dv_xor, dv_rows _ _ _ _ _ (k5 b) q hq, (hZ b).v4 q hq, Zm]
    unfold dI; congr 1
    exact inm_read64 (m := M4 b) (m' := M5 b) (S4 b).inm (S5 b).inm (by omega) q hq (by omega)
  -- eor v8, v8, v0
  refine kmi_q809l hR eorH eorH_ok 0x9a64 0x100aa64#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C4 (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorH_s, eorH_v, List.foldl_nil]
  -- ldp q24, q25, [sp]
  refine kldpQ hR 0x100aa68#64 0x100aa6c#64 0x9a68 24#5 25#5 0#64 (F - 128#64) (by decide +kernel) C4 (raN.at_q809l _)
    (fun b => by show ((Z b).sp &&& _) = _; rw [Zsp]; exact gal_q809l X hlo)
    (fun b => by show (Z b).sp + _ = _; rw [Zsp]; exact BitVec.add_zero _)
    (fun b => by have := G16 b 0 (by omega); rwa [BitVec.add_zero] at this)
    (fun b => G16 b 16 (by omega)) ?_
  refine kmi_q809l hR eorI eorI_ok 0x9a6c 0x100aa6c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C4 (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorI_s, eorI_v, List.foldl_nil]
  -- ldp q26, q27, [sp, #0x20]
  refine kldpQ hR 0x100aa70#64 0x100aa74#64 0x9a70 26#5 27#5 0x20#64 (F - 128#64 + 32#64) (by decide +kernel) C4
    (raN.at_q809l _)
    (fun b => by show ((Z b).sp &&& _) = _; rw [Zsp]; exact gal_q809l X hlo)
    (fun b => by show (Z b).sp + _ = _; rw [Zsp])
    (fun b => G16 b 32 (by omega))
    (fun b => by rw [gadd_q809l 32 16]; refine G16 b _ ?_; omega) ?_
  refine kmi_q809l hR eorJ eorJ_ok 0x9a74 0x100aa74#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C4 (raN.seg_q809l _ 2 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorJ_s, eorJ_v, List.foldl_nil]
  -- st1 {v8-v11}, [x0], #64 (block i + 4)
  refine kst1m hR 0x100aa7c#64 0x100aa80#64 0x9a7c 0#5 8#5 (out + BitVec.ofNat 64 (64 * (i + 4))) M5
    (by decide +kernel) C4 (raN.at_q809l _) rfl (fun b => (hZ b).x0)
    (fun b => by rw [Zm]; exact canWrite_rw_q809l (rwOut X b (S4 b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk, hM5]
      simp only [wb, setVr_m]
      rw [← Zm]
      apply wblk_congr
      intro q hq
      rw [Zm, ← E4 b q hq]
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]) ?_
  -- ld1 {v8-v11}, [x1], #64 (block i + 6)
  refine kld1 hR 0x100aa80#64 0x100aa84#64 0x9a80 0#2 4 1#5 8#5 true (inp + BitVec.ofNat 64 (64 * (i + 6)))
    (by decide +kernel) C5 (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [Poly.set, if_false]; exact (hZ b).x1)
    (fun b => rdIn X b (S5 b).frm.w _ _ (by omega)) ?_
  refine kmi_q809l hR eorK eorK_ok 0x9a84 0x100aa84#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C5 (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorK_s, eorK_v, List.foldl_nil]
  -- st1 {v12-v15}, [x0], #64 (block i + 5)
  refine kst1m hR 0x100aa94#64 0x100aa98#64 0x9a94 0#5 12#5 (out + BitVec.ofNat 64 (64 * (i + 5))) M6
    (by decide +kernel) C5 (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => canWrite_rw_q809l (rwOut X b (S5 b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk, hM6]
      unfold wb
      apply wblk_congr
      intro q hq
      rw [← E5 b q hq]
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]) ?_
  -- ld1 {v12-v15}, [x1], #64 (block i + 7)
  refine kld1 hR 0x100aa98#64 0x100aa9c#64 0x9a98 0#2 4 1#5 12#5 true (inp + BitVec.ofNat 64 (64 * (i + 7)))
    (by decide +kernel) C6 (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => rdIn X b (S6 b).frm.w _ _ (by omega)) ?_
  refine kmi_q809l hR eorL eorL_ok 0x9a9c 0x100aa9c#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C6 (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorL_s, eorL_v, List.foldl_nil]
  -- st1 {v16-v19}, [x0], #64 (block i + 6)
  refine kst1m hR 0x100aaac#64 0x100aab0#64 0x9aac 0#5 16#5 (out + BitVec.ofNat 64 (64 * (i + 6))) M7
    (by decide +kernel) C6 (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => canWrite_rw_q809l (rwOut X b (S6 b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk, hM7]
      unfold wb
      apply wblk_congr
      intro q hq
      unfold dI
      rw [← dv_rows _ _ _ _ _ (k6 b) q hq, ← inm_read64 (m := M5 b) (m' := M6 b) (S5 b).inm (S6 b).inm (by omega) q hq
        (by omega), ← dv_rd _ _ q hq, ← dv_xor]
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12,
        if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]) ?_
  refine kmi_q809l hR eorM eorM_ok 0x9ab0 0x100aab0#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) C7 (raN.seg_q809l _ 5 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, eorM_s, eorM_v, List.foldl_nil]
  -- st1 {v20-v23}, [x0], #64 (block i + 7)
  refine kst1m hR 0x100aac4#64 0x100aac8#64 0x9ac4 0#5 20#5 (out + BitVec.ofNat 64 (64 * (i + 7))) M8
    (by decide +kernel) C7 (raN.at_q809l _) rfl
    (fun b => by
      simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Cx.fadd_q809l]; congr 2 <;> omega)
    (fun b => canWrite_rw_q809l (rwOut X b (S7 b).frm.w _ _ (by omega)))
    (fun b => by
      rw [st4_wblk, hM8]
      unfold wb
      apply wblk_congr
      intro q hq
      unfold dI
      rw [← dv_rows _ _ _ _ _ (k7 b) q hq, ← inm_read64 (m := M6 b) (m' := M7 b) (S6 b).inm (S7 b).inm (by omega) q hq
        (by omega), ← dv_rd _ _ q hq, ← dv_xor]
      congr 1 <;> simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12,
        if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]) ?_
  suffices H : ∀ Y : Bool → Vw, (∀ b, (Y b).m = M8 b ∧ (Y b).sp = (Z b).sp ∧ (Y b).ps = (Z b).ps ∧
      (Y b).r 0#5 = out + BitVec.ofNat 64 (64 * (i + 8)) ∧ (Y b).r 1#5 = inp + BitVec.ofNat 64 (64 * (i + 8)) ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → (Y b).r j = (Z b).r j) ∧
      (Y b).v 0#5 = vshl ((Z b).v 31#5) 1 ∧
      (Y b).v 24#5 = (M4 b).read128 (F - 128#64) ∧ (Y b).v 25#5 = (M4 b).read128 (F - 128#64 + 16#64) ∧
      (Y b).v 26#5 = (M4 b).read128 (F - 128#64 + 32#64) ∧
      (Y b).v 27#5 = (M4 b).read128 (F - 128#64 + 32#64 + 16#64) ∧
      (∀ j : BitVec 5, j ∈ [28#5, 29#5, 30#5, 31#5] → (Y b).v j = (Z b).v j)) →
      Reach k E (fun b => mk (E b) (Y b) 0x100aac8#64) Q by
    refine H _ (fun b => ⟨rfl, rfl, rfl, ?_, ?_, fun j h0 h1 => ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩)
    · simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Cx.fadd_q809l]; congr 2 <;> omega
    · simp (config := { decide := true }) only [Poly.set, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Cx.fadd_q809l]; congr 2 <;> omega
    · simp only [Poly.set, h0, h1, if_false, ↓reduceIte, setVr_r]
    · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
    · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Zm]
    · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Zm]
    · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Zm]
    · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12, if_true,
        if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
      rw [Zm]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;>
        simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, setVr_vf_q809l, ldvA8, ldvA12, if_true,
          if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
  intro Y hY
  have Yc : ∀ b, Code (Y b).m := fun b => by rw [(hY b).1, hM8]; exact X.code' (blk_mem X b (S7 b) (by omega) _
    (fun j _ => rfl)).1
  refine kmi_q809l hR addN addN_ok 0x9ac8 0x100aac8#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) Yc (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  simp only [foldl_mi_q809l, addN_s, addN_v, List.foldl_nil]
  refine cont _ (fun b => ?_)
  obtain ⟨Ym, Ysp, Yps, Y0, Y1, Yr, Yv0, Y24, Y25, Y26, Y27, Yv⟩ := hY b
  have BM := blk_mem X b (S7 b) (by omega) _ (fun j _ => rfl)
  have mm : (Y b).m = wblk (M7 b) (out + BitVec.ofNat 64 (64 * (i + 7)))
      (dI (key b) (nonce b) ctr (i + 7) (M7 b) inp) := by rw [Ym, hM8]; rfl
  have rU : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → (Y b).r j = (U b).r j := fun j h0 h1 => by
    rw [Yr j h0 h1, (hZ b).r j h0 h1]
  have rV : ∀ j : BitVec 5, j ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5, 30#5, 31#5] → j ≠ 0#5 → j ≠ 1#5 →
      (Y b).r j = (V b).r j := fun j hj h0 h1 => by rw [rU j h0 h1, (hU b).oth j hj]
  have vV : ∀ j : BitVec 5, j ∈ [28#5, 29#5, 30#5, 31#5] → j ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5] →
      j ∉ [0#5, 1#5, 2#5, 3#5, 24#5, 25#5, 26#5, 27#5] → (Y b).v j = (V b).v j := fun j hj h1 h2 => by
    rw [Yv j hj, vZ b j h1 h2]
  have one : (Y b).v 0#5 = P4 8#32 0#32 0#32 0#32 := by
    rw [Yv0, vZ b 31#5 (by decide) (by decide), (hV b).one, vshl_four]
  -- the stack reads, back to `V`
  have e0 : F - 128#64 = F - 128#64 + BitVec.ofNat 64 0 := by simp
  have R4 : ∀ c, c + 16 ≤ 288 → (M4 b).read128 (F - 128#64 + BitVec.ofNat 64 c) =
      (V b).m.read128 (F - 128#64 + BitVec.ofNat 64 c) := fun c hc => by
    rw [hM4]; dsimp only; rw [wb_rd128 X hlo _ _ (by omega) c hc, hM3]; dsimp only
    rw [wb_rd128 X hlo _ _ (by omega) c hc, (hU b).m, wblk_rd128 X hlo _ _ _ (by omega) c hc]
  have R8 : ∀ c, c + 16 ≤ 288 → (Y b).m.read128 (F - 128#64 + BitVec.ofNat 64 c) =
      (M4 b).read128 (F - 128#64 + BitVec.ofNat 64 c) := fun c hc => by
    rw [Ym, hM8]; dsimp only; rw [wb_rd128 X hlo _ _ (by omega) c hc, hM7]; dsimp only
    rw [wb_rd128 X hlo _ _ (by omega) c hc, hM6]; dsimp only
    rw [wb_rd128 X hlo _ _ (by omega) c hc, hM5]; dsimp only
    rw [wb_rd128 X hlo _ _ (by omega) c hc]
  have A0 : (Y b).v 24#5 = (V b).m.read128 (F - 128#64) := by rw [Y24, e0, R4 0 (by omega)]
  have A1 : (Y b).v 25#5 = (V b).m.read128 (F - 128#64 + 16#64) := by rw [Y25]; exact R4 16 (by omega)
  have A2 : (Y b).v 26#5 = (V b).m.read128 (F - 128#64 + 32#64) := by rw [Y26]; exact R4 32 (by omega)
  have A3 : (Y b).v 27#5 = (V b).m.read128 (F - 128#64 + BitVec.ofNat 64 48) := by
    rw [Y27, gadd_q809l 32 16]; exact R4 48 (by omega)
  have sd := (hV b).sd
  refine ⟨hge, ?_, ?_, (S1 b).plen, (S1 b).nw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hlt q hq => ?_,
    fun t ht => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  all_goals dsimp only
  · rw [mm]; exact BM.1
  · rw [mm]; exact BM.2.1
  · rw [mm]; exact BM.2.2.1
  · rw [mm]; exact BM.2.2.2
  · exact Y0
  · exact Y1
  · rw [rV 2#5 (by simp) (by decide) (by decide)]; exact (hV b).x2
  · rw [Yps, (hZ b).ps, (hU b).ps]; exact (hV b).ps
  · rw [rV 29#5 (by simp) (by decide) (by decide)]; exact (hV b).x29
  · rw [rV 31#5 (by simp) (by decide) (by decide)]; exact (hV b).r31
  · rw [Ysp, Zsp]
  · by_cases h6 : q = 6
    · subst h6
      show (Y b).r 28#5 = _
      rw [rU 28#5 (by decide) (by decide), (hU b).x28, show (V b).r 28#5 = _ from (hV b).st 6 (by omega)]
      simp only [sw, initState_eq, List.getD]
      show pk (ctr + BitVec.ofNat 32 (i + 1)) _ + _ = pk (ctr + BitVec.ofNat 32 (i + 8)) _
      rw [pk_add7 _ _ ?_]
      · congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · have := (S1 b).nw
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : i + 8 < (n + 63) / 64 := by omega
        omega
    · have hm : sreg[q]'(by simp [sreg]; omega) ∈ [2#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 29#5, 30#5, 31#5] := by
        obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg]
      have h0 : sreg[q]'(by simp [sreg]; omega) ≠ 0#5 := by
        obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg]
      have h1 : sreg[q]'(by simp [sreg]; omega) ≠ 1#5 := by
        obtain _|_|_|_|_|_|_|_|q := q <;> first | omega | simp [sreg]
      rw [rV _ hm h0 h1, (hV b).st q hq]
      exact sw_ctr _ _ _ _ q hq h6
  · rcases t with _|_|_|_|t
    all_goals try omega
    all_goals simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, if_true, if_false,
      Nat.reduceAdd, ↓reduceIte, BitVec.ofNat_eq_ofNat]
    all_goals rw [A0, A1, A2, one]
    · rw [A3]; exact rows_add8 (sd 0 (by omega)) (by omega)
    · rw [vV 28#5 (by simp) (by decide) (by decide), (hV b).v28]; exact rows_add8 (sd 1 (by omega)) (by omega)
    · rw [vV 29#5 (by simp) (by decide) (by decide), (hV b).v29]; exact rows_add8 (sd 2 (by omega)) (by omega)
    · rw [vV 30#5 (by simp) (by decide) (by decide)]; exact rows_add8 (hV b).d30 (by omega)
  · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
    rw [vV 31#5 (by simp) (by decide) (by decide)]; exact (hV b).one
  · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
    rw [A0, e0, R8 0 (by omega), R4 0 (by omega)]
  · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
    rw [A1, R8 16 (by omega), R4 16 (by omega)]
  · simp (config := { decide := true }) only [vrun, List.foldl, VOp.f, vupd, if_true, if_false, ↓reduceIte, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, setVr_m, setVr_r]
    rw [A2, R8 32 (by omega), R4 32 (by omega)]
  · rw [Ym, hM8]; dsimp only; rw [wb_rd64 X _ _ (by omega) _ (by omega), hM7]; dsimp only
    rw [wb_rd64 X _ _ (by omega) _ (by omega), hM6]; dsimp only
    rw [wb_rd64 X _ _ (by omega) _ (by omega), hM5]; dsimp only
    rw [wb_rd64 X _ _ (by omega) _ (by omega), hM4]; dsimp only
    rw [wb_rd64 X _ _ (by omega) _ (by omega), hM3]; dsimp only
    rw [wb_rd64 X _ _ (by omega) _ (by omega), (hU b).m, wblk_rd64 X _ _ _ (by omega) _ (by omega)]
    exact (hV b).dsv q hq

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Iter512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: one pass of the 512-byte loop (`0x1009a9c .. 0x100aad8`) and the loop itself
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The loop-head invariant again after a pass that leaves at least 512 bytes. -/
theorem O5_of_L5 {E : State} {F lo out inp : BitVec 64} {n : Nat} {key nonce P : List (BitVec 8)}
    {ctr : BitVec 32} {i : Nat} {V : Vw} (h : L5 E F lo out inp n key nonce P ctr i V) (hn : n < 2 ^ 64)
    (hge : 512 ≤ n - 64 * (i + 8)) : O5 E F lo out inp n key nonce P ctr (i + 8) V := by
  have lt : 64 * (i + 8) < n := by omega
  refine ⟨sh_of_q809l h.w h.sv lt h.plen h.nw h.outm h.inm, h.x0, h.x1, hge, ?_, h.x29, h.r31, h.sp, h.st lt,
    h.d, h.one, h.s0, h.s1, h.s2, h.dsv⟩
  rw [h.x2]
  have := h.ge
  apply BitVec.eq_of_toNat_eq
  have e : ((0x200#12).zeroExtend 64 : BitVec 64).toNat = 512 := rfl
  rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n - 64 * i - 512 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n - 64 * (i + 8) - 512 < 2 ^ 64 by omega)]
  omega

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- One pass: eight blocks from the loop head to the branch `b.hs` at `0x100aad8`. -/
theorem pass512 (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, O5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, L5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x100aad8#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x1009a9c#64) Q := by
  refine head512 X raN hlo key nonce P ctr i V hV (fun W1 h1 => ?_)
  refine rounds5 X raN 0x8b4c 0x1009b4c#64 rfl (by decide) (by decide) (by decide) (by decide +kernel)
    (fun n hn => body512_dec1 n hn) (by decide +kernel) key nonce P ctr i i 0 W1 h1 (fun W2 h2 => ?_)
  rw [show (0x1009b4c#64 : BitVec 64) + 0x668#64 = 0x100a1b4#64 from rfl]
  refine mid512_q809l X raN hlo key nonce P ctr i W2 h2 (fun W3 h3 => ?_)
  refine rounds5 X raN 0x92a4 0x100a2a4#64 rfl (by decide) (by decide) (by decide) (by decide +kernel)
    (fun n hn => body512_dec2 n hn) (by decide +kernel) key nonce P ctr i (i + 1) 5 W3 h3 (fun W4 h4 => ?_)
  rw [show (0x100a2a4#64 : BitVec 64) + 0x668#64 = 0x100a90c#64 from rfl]
  refine finA512 X raN hlo key nonce P ctr i W4 h4 (fun W5 h5 => ?_)
  refine finB512 X raN key nonce P ctr i W5 h5 (fun U hU => ?_)
  refine finC1 X raN key nonce P ctr i W5 U h5 hU (fun Z hZ => ?_)
  exact finC2 X raN hlo key nonce P ctr i W5 U Z h5 hU hZ cont

/-- The 512-byte loop from block `i` to the end of the call. -/
theorem loop512 (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, O5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) :
    Reach k E (fun b => mk (E b) (V b) 0x1009a9c#64) (Fin' E F lo out n key nonce P ctr) := by
  suffices H : ∀ m i (V : Bool → Vw), n - 64 * i ≤ 64 * m →
      (∀ b, O5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (V b)) →
      Reach k E (fun b => mk (E b) (V b) 0x1009a9c#64) (Fin' E F lo out n key nonce P ctr) from
    H n i V (by omega) hV
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i V hm hV
  refine pass512 X raN hlo key nonce P ctr i V hV (fun W hW => ?_)
  have hn := X.hn
  have hge := (hW false).ge
  have psc : ∀ b, (W b).ps.c = decide (512 ≤ n - 64 * (i + 8)) := fun b => by
    rw [(hW b).ps, cmpf_c_q809l, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show ((0x200#12).zeroExtend 64 : BitVec 64).toNat = 512 from rfl]
    exact decide_eq_decide.mpr (by omega)
  by_cases h5 : 512 ≤ n - 64 * (i + 8)
  · refine kpure_q809l X.hR (fun b => W b) 0x100aad8#64 0x1009a9c#64 0x9ad8 _ (by decide +kernel)
      (fun b => X.code' (hW b).w) (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xffffffffffffefc4#64 _ .CS true (by
        show (W b).ps.c = true; rw [psc]; simp [h5]) rfl) ?_
    exact ih (m - 8) (by omega) (i + 8) W (by omega) (fun b => O5_of_L5 (hW b) hn h5)
  · refine kpure_q809l X.hR (fun b => W b) 0x100aad8#64 0x100aadc#64 0x9ad8 _ (by decide +kernel)
      (fun b => X.code' (hW b).w) (raN.at_q809l _)
      (fun b => ex_bcond_q809l _ _ _ 0xffffffffffffefc4#64 _ .CS false (by
        show (W b).ps.c = false; rw [psc]; simp [h5]) rfl) ?_
    exact exit512_q809l X raN hlo key nonce P ctr i W hW (by omega)

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.P512
/-!
# q794n: the 512-byte path (`0x1009a44 ..`), stated
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem path512_q809l_oai (X : Cx E F lo out inp n) (raN : RaOutN E) (key nce : BitVec 64) (ctr : BitVec 32)
    (himg : ∀ b, ImageLoaded (E b))
    (h512 : 512 ≤ n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (hct : ∀ b, (E b).mem.read32 nce = ctr)
    (kb : key.toNat + 32 ≤ 2 ^ 64) (nb : nce.toNat + 16 ≤ 2 ^ 64)
    (krd : ∀ b a, InBuf (key, 32) a → IsReadable (E b).mem a)
    (nrd : ∀ b a, InBuf (nce, 16) a → IsReadable (E b).mem a)
    (kns : ∀ a, InBuf (key, 32) a → ¬ stackBelow lo (F + 160#64) a)
    (nns : ∀ a, InBuf (nce, 16) a → ¬ stackBelow lo (F + 160#64) a)
    (hlo : lo.toNat + 128 ≤ F.toNat)
    (V : Bool → Vw) (hV : ∀ b, PS (E b) F lo out inp n key nce (V b)) :
    Reach k E (fun b => mk (E b) (V b) 0x1009a44#64)
      (Fin' E F lo out n (fun b => readBytes (E b).mem key 32)
        (fun b => readBytes (E b).mem (nce + 4#64) 12) (fun b => readBytes (E b).mem inp n) ctr) := by
  exact setup512_q809l X raN key nce ctr himg h512 nw hct kb nb krd nrd kns nns hlo V hV
    (fun W hW => loop512 X raN hlo _ _ _ ctr 0 W hW)

end

end Q794N
end

theorem solution : type_of% @Q794N.path512_q809l_oai := @Q794N.path512_q809l_oai

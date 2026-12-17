-- Prove2me | solution 1 for Q770.i_mov32_q854s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T19:01:00.53859+00:00
-- url     : https://prove2.me/submissions/4836e2b3-9007-4f05-a9db-07694645a748

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_b5.hex_43.Def_Q854S001
import Definitions.hex_0c.hex_fb.Def_Q854S003
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt

section
-- module Solutions.Q854S.Q770.Common
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Instruction fetch from `ImageLoaded` -/

/-- Fetch from a memory holding the code: `a = 0x1001000 + o`. -/
theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) :=
  Arm64Ct.fetch_of_codeAt prog hc a o (by rw [ha, BitVec.ofNat_add]) ho h4 (by decide) (by decide)

end Q770
end

section
-- module Solutions.Q854S.Q770.SysStep
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

/-! ## 64-bit loads after stores -/

/-! ## States -/

variable (k : State → State) (e : State)

variable {k e}

theorem go {r r' : BitVec 5 → BitVec 64} {sp sp' pc pc' : BitVec 64} {ps ps' : PState}
    {m m' : Memory} {s' : State} {tr eff : List Effect} (he : Entry e) (o : Nat) (inst : Instr)
    (hc : Code m) (hpc : pc = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some inst) (hns : inst ≠ .system false 0#16)
    (hex : execInstPure inst (mk e r sp pc ps m) = mk e r' sp' pc' ps' m')
    (heff : instEffects (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') inst = eff)
    (hrest : Run k e (mk e r' sp' pc' ps' m') s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: eff ++ tr) := by
  have hf : (kernelProgram k).fetchMem m pc = some inst := by
    rw [fetch _ hc pc o hpc ho.1 ho.2.1, hdec]
  have hstop : ¬ NStop e (mk e r sp pc ps m) := by
    rintro ((⟨_, h, _⟩ | ⟨c, h⟩ | ⟨c, h⟩) | h | h)
    · have h' : pc = e.regs.read 30 := h
      have := he.ret
      rw [← h', hpc, BitVec.toNat_ofNat] at this
      omega
    · have h' : e.status = .Exited c := h
      rw [he.run] at h'; cases h'
    · have h' : e.status = .Signaled c := h
      rw [he.run] at h'; cases h'
    · exact absurd h (Nat.not_lt.2 hspn.le)
    · have h' : InMain pc := h
      unfold InMain at h'
      rw [hpc, BitVec.toNat_ofNat] at h'
      omega
  have hstep : Step (kernelProgram k) (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') := by
    rw [← hex]
    exact Step.exec (prog := kernelProgram k) (s := mk e r sp pc ps m) he.run hf hns
  have := RunTo.step (stop := NStop e) hstop hstep hrest
  have eq : stepEffects (kernelProgram k) (mk e r sp pc ps m) (mk e r' sp' pc' ps' m')
      = .pc pc :: eff := by
    unfold stepEffects
    have hf' : (kernelProgram k).fetchMem (mk e r sp pc ps m).mem (mk e r sp pc ps m).pc
        = some inst := hf
    rw [hf', ← heff]
    rfl
  rw [eq] at this
  exact this

/-! ## Instruction forms -/

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

theorem dit_mk (he : Entry e) : (mk e r sp pc ps m).dit = true := he.dit

theorem instEffects_cov (s s' : State) (inst : Instr) (h : s.dit = true)
    (c : isDitCovered inst = true) : instEffects s s' inst = instEffectsBase s s' inst := by
  simp only [instEffects, h, c, Bool.and_self, if_true]

theorem rd_gpr (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg64 (.gpr n) = r n := by
  show (if n == 31#5 then 0#64 else r n) = r n
  rw [h]; rfl

theorem wr_gpr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := by
  unfold CpuState.writeReg64 mk
  simp only [h]
  rfl

variable {s' : State} {tr : List Effect}

/-- `mov wd, wn` -/
theorem i_mov32_q854s_oai (he : Entry e) (o : Nat) (d n : BitVec 5) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hrest : Run k e (mk e (upd r d (((r n).setWidth 32).setWidth 64)) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · have e1 : ((mk e r sp pc ps m).readReg .W32 (.gpr n)) = ((r n).setWidth 32).setWidth 64 := by
      show ((((mk e r sp pc ps m).readReg64 (.gpr n)).truncate 32).zeroExtend 64) = _
      rw [rd_gpr n hn]
    have e0 : ((mk e r sp pc ps m).readReg .W32 .xzr) = 0#64 := rfl
    simp only [execInstPure, execLogicalShift, e0, e1, shiftVal, shift32, evalLogical]
    unfold CpuState.writeReg
    simp only [wr_gpr d hd]
    refine congrArg (fun v => (mk e (upd r d v) sp pc ps m).advancePC) ?_
    change BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (0#64 ||| BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
        (BitVec.setWidth 32 (r n))) <<< (0 % 32)))))) = BitVec.setWidth 64 (BitVec.setWidth 32 (r n))
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h : i < 32 <;> simp [BitVec.getLsbD_setWidth, h, hi]
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

/-! Loads and stores -/

end Forms

end Q770
end

theorem solution : type_of% @Q770.i_mov32_q854s_oai := @Q770.i_mov32_q854s_oai

-- Prove2me | solution 1 for Q770.i_ldp_post_q854s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T19:00:57.00764+00:00
-- url     : https://prove2.me/submissions/5b735544-0ef3-4cc3-b51d-24aaf645fc63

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

theorem spal (h : sp.toNat % 16 = 0) : (mk e r sp pc ps m).spAligned = true := by
  have : sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  unfold CpuState.spAligned
  simpa [mk] using this

theorem instEffects_cov (s s' : State) (inst : Instr) (h : s.dit = true)
    (c : isDitCovered inst = true) : instEffects s s' inst = instEffectsBase s s' inst := by
  simp only [instEffects, h, c, Bool.and_self, if_true]

theorem wr_gpr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := by
  unfold CpuState.writeReg64 mk
  simp only [h]
  rfl

variable {s' : State} {tr : List Effect}

/-! Loads and stores -/

theorem al_sp (h : sp.toNat % 16 = 0) (a : AddrMode) (ha : a.baseReg = .sp) :
    checkAddrSPAligned (mk e r sp pc ps m) a = true := by
  unfold checkAddrSPAligned
  rw [ha]
  exact spal h

/-- `ldp xa, xb, [sp], #off` -/
theorem i_ldp_post_q854s_oai (he : Entry e) (o : Nat) (a b : BitVec 5) (off eb nsp va vb : BitVec 64)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off)))
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hsp : sp.toNat % 16 = 0)
    (hnsp : sp + off = nsp) (heb : sp + 8#64 = eb)
    (hw : m.canRead sp 8 = true) (hw2 : m.canRead eb 8 = true)
    (hva : m.read64 sp = va) (hvb : m.read64 eb = vb)
    (hrest : Run k e (mk e (upd (upd r a va) b vb) nsp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memRead sp 8, .memRead eb 8] ++ tr) := by
  have hw' : (mk e r sp pc ps m).mem.canRead sp 8 = true := hw
  have hw2' : (mk e r sp pc ps m).mem.canRead eb 8 = true := hw2
  have hal : checkAddrSPAligned (mk e r sp pc ps m) (.PostIndex .sp off) = true := al_sp hsp _ rfl
  have hea' : (mk e r sp pc ps m).readReg64 .sp = sp := rfl
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execLdp, hal, evalAddrMode, hea', MemWidth.bytes, heb, hw', hw2',
      Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, hnsp]
    show ((((mk e r sp pc ps m).writeReg64 .sp nsp).writeReg .W64 (.gpr a) (m.read64 sp)).writeReg
      .W64 (.gpr b) (m.read64 eb)).advancePC = _
    rw [hva, hvb]
    have : (mk e r sp pc ps m).writeReg64 .sp nsp = mk e r nsp pc ps m := rfl
    unfold CpuState.writeReg
    simp only [this, wr_gpr a ha, wr_gpr b hb]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]
    simp only [instEffectsBase, pairMemWidth, hal, evalAddrMode, hea', MemWidth.bytes, heb, hw',
      hw2', Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, if_true]

end Forms

end Q770
end

theorem solution : type_of% @Q770.i_ldp_post_q854s_oai := @Q770.i_ldp_post_q854s_oai

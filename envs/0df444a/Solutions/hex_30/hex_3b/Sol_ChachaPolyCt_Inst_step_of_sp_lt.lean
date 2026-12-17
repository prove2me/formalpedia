-- Prove2me | solution 1 for ChachaPolyCt.Inst.step_of_sp_lt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:19:16.366685+00:00
-- url     : https://prove2.me/submissions/41a7ca44-9ed0-413a-934e-de778a2ae7db

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

section
section
/-!
# Instance layer, part B: stops, steps and calls of the two runs; low equivalence

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about the nested stop
`NStop`, one lockstep step of the executable's code, tail calls, monotonicity of `CtCall`, leaf
contracts from lockstep runs, and low equivalence after register and memory updates. Lifted from
q812 (Wrap, Calloc1, Realloc3S, ReallocG, AllocMetaV3_ZZG, Weak, ImplW, ReallocF, ReallocN) and
q794 (Bridge).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Not a stop -/

theorem not_nstop_of_sp_lt_dev {Outer : BitVec 64 → Prop} {t u : State}
    (hrun : u.status = .Running) (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ Outer u.pc) :
    ¬ Arm64Ct.NStop Outer t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · exact hm h

/-! ## One lockstep step of the executable's code -/

theorem step_of_sp_lt_dev {k : State → State} {s S T : Bool → State} {Q : (Bool → State) → Prop}
    (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord scriptElfAt o) = some i) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hm : ¬ InMain (0x1001000#64 + BitVec.ofNat 64 o))
    (hg : Arm64Ct.GoodAt 0x1001000#64 scriptElfAt 0xe000 S)
    (hpc : ∀ b, (S b).pc = 0x1001000#64 + BitVec.ofNat 64 o)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) T Q) :
    Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) _ o i eff (fun b _ => T b) hdec rfl ho h4 hi hg hpc
    (fun b => not_nstop_of_sp_lt_dev (hg b).2.1 (hsp b) (by rw [hpc b]; exact hm)) hx he hc h

/-! ## Calls -/

/-! ## Low equivalence -/

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {k : State → State} {s S T : Bool → State} {Q : (Bool → State) → Prop}
    (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord scriptElfAt o) = some i) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hm : ¬ InMain (0x1001000#64 + BitVec.ofNat 64 o))
    (hg : Arm64Ct.GoodAt 0x1001000#64 scriptElfAt 0xe000 S)
    (hpc : ∀ b, (S b).pc = 0x1001000#64 + BitVec.ofNat 64 o)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) T Q) :
    Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q := by
  apply ChachaPolyCt.Inst.step_of_sp_lt_dev <;> assumption

end

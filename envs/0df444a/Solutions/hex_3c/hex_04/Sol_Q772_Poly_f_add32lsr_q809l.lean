-- Prove2me | solution 1 for Q772.Poly.f_add32lsr_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:45.53469+00:00
-- url     : https://prove2.me/submissions/d6d8a638-6a73-44cc-b37c-e09811134ab1

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem addc32 (a b : BitVec 32) : (AddWithCarry32 a b false).1 = a + b := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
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

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMul
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

theorem sem_of {i : Instr} {V W : Vw} {pc : BitVec 64}
    (h : execInstPure i (mk default V 0#64) = mk default W pc) : sem i V = W := by
  unfold sem
  rw [h]
  rfl

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinS
/-!
# q772 Poly1305: `sem` lemmas for the instructions of the final reduction
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem f_add32lsr_q809l_oai (V : Vw) (d n m : BitVec 5) (a : Nat) (ha : a < 32) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    sem (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr m) .LSR a) V
      = setR V d (zx (lo32 (V.r n) + lo32 (V.r m) >>> a)) := by
  refine sem_of (pc := 4#64) ?_
  have s : shiftVal .W32 (zx (lo32 (V.r m))) .LSR a = zx (lo32 (V.r m) >>> a) := by
    show zx (shift32 (lo32 (zx (lo32 (V.r m)))) .LSR a) = _
    rw [lo32_zx_q809l]
    show zx (lo32 (V.r m) >>> (a % 32)) = _
    rw [Nat.mod_eq_of_lt ha]
  simp only [execInstPure, execAddSubShift, r32 default V 0#64 n hn, r32 default V 0#64 m hm, s,
    evalAddSub, Bool.false_eq_true, if_false]
  rw [w32 default V 0#64 4#64 d _ hd rfl]
  show mk default (setR V d (zx (lo32 (zx (AddWithCarry32 (lo32 (zx (lo32 (V.r n))))
    (lo32 (zx (lo32 (V.r m) >>> a))) false).1)))) 4#64 = _
  simp only [lo32_zx_q809l, addc32]

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.f_add32lsr_q809l_oai := @Q772.Poly.f_add32lsr_q809l_oai

-- Prove2me | solution 1 for Q772.Poly.f_ubfm32_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:54.370992+00:00
-- url     : https://prove2.me/submissions/c5f5de4e-2ec3-46f6-bc11-d8f09b73463f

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

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

theorem ex_ubfx32 (immr imms : Nat) (x : BitVec 32)
    (hx : lo32 (evalBitfield .W32 .UBFM (zx (lo32 (V.r d))) (zx (lo32 (V.r n))) immr imms) = x) :
    execInstPure (.bitfield .W32 .UBFM (.gpr d) (.gpr n) immr imms) (mk E V pc)
      = mk E (setR V d (zx x)) pc' := by
  subst hx
  simp only [execInstPure, execBitfield, r32 E V pc n hn, r32 E V pc d hd]
  exact w32 E V pc pc' d _ hd hpc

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

theorem f_ubfm32_q809l_oai (V : Vw) (d n : BitVec 5) (r : Nat) (hr : r < 32) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    sem (.bitfield .W32 .UBFM (.gpr d) (.gpr n) r 31) V = setR V d (zx (lo32 (V.r n) >>> r)) := by
  refine sem_of (pc := 4#64) ?_
  refine ex_ubfx32 default V 0#64 4#64 d n hd hn rfl r 31 _ ?_
  have e : evalBitfield .W32 .UBFM (zx (lo32 (V.r d))) (zx (lo32 (V.r n))) r 31
      = zx (lo32 (zx (lo32 (V.r n))) >>> (r % 32)) := by
    have : ∀ a b : BitVec 64, evalBitfield .W32 .UBFM a b r 31
        = ((((b.truncate 32).zeroExtend 64) >>> (r % 32)).truncate 32).zeroExtend 64 :=
      fun _ _ => rfl
    rw [this]
    show _ = zx _
    refine congrArg zx ?_
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [lo32, zx, hi, BitVec.getLsbD_setWidth]
    omega
  rw [e, lo32_zx_q809l, lo32_zx_q809l, Nat.mod_eq_of_lt hr]

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.f_ubfm32_q809l_oai := @Q772.Poly.f_ubfm32_q809l_oai

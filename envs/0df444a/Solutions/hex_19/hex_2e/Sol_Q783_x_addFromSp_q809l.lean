-- Prove2me | solution 1 for Q783.x_addFromSp_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:19.77743+00:00
-- url     : https://prove2.me/submissions/56445559-e312-49d8-ac98-1048a939c461

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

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

/-! ## Reading permissions -/

/-! ## Flags and arithmetic -/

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

theorem wr64 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W64 (.gpr d) v = st e (R.write d v) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem adv : (st e R V M pc ps).advancePC = st e R V M (pc + 4#64) ps := rfl

/-! ## 64-bit arithmetic -/

/-! ## 32-bit -/

/-! ## Control flow -/

end Q772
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

theorem addc64' (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

end Q783
end

section
-- module Solutions.Q809L.Q783.ChWrapPro
/-!
# q783: the prologue of `CRYPTO_chacha_20`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

section
variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}

theorem x_addFromSp_q809l_oai (d : BitVec 5) (hd : (d == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (st e R V M pc ps)
      = st e (R.write d (e.sp + imm.zeroExtend 64)) V M (pc + 4#64) ps := by
  have r : (st e R V M pc ps).readReg .W64 .sp = e.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, addc64']
  rw [wr64 hd, adv]

end

end Q783
end

theorem solution : type_of% @Q783.x_addFromSp_q809l_oai := @Q783.x_addFromSp_q809l_oai

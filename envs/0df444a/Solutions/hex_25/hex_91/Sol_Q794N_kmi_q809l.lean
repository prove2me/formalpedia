-- Prove2me | solution 1 for Q794N.kmi_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:24.525572+00:00
-- url     : https://prove2.me/submissions/7450d78f-f700-4011-b427-6b59ad96c5e4

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_83.hex_1f.Thm_Q772_Poly_lo32_zx_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l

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

/-! ## Register instructions

Each is stated as a new value of one register. -/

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

/-! ## Memory instructions -/

/-! ## Other register and control instructions -/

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

theorem toNat_ln (x : BitVec 128) (j : Nat) : (ln x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  simp [ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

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

/-! ## Stepping through a mixed block -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.MixOp
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: straight-line blocks of register-only scalar instructions (`Op`) and vector instructions
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem MI.exec (x : MI) (h : x.ok = true) (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure x.instr (mk E V pc) = mk E (x.f V) (pc + 4#64) := by
  cases x with
  | s o => exact op_exec o h E V pc
  | v i =>
    simp only [MI.ok, Bool.and_eq_true] at h
    obtain ⟨⟨h1, -⟩, -⟩ := h
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h1
    simp only [MI.instr, MI.f, ho]
    exact vexec i o ho E V pc

theorem MI.cov (x : MI) (h : x.ok = true) : isDitCovered x.instr = true ∧
    (∀ s s' : State, instEffectsBase s s' x.instr = []) ∧ x.instr ≠ .system false 0#16 := by
  cases x with
  | s o => exact op_cov o
  | v i =>
    simp only [MI.ok, Bool.and_eq_true] at h
    exact ⟨h.1.2, baseNil_ok i h.2, baseNil_sys i h.2⟩

theorem MI.sp (x : MI) (V : Vw) : (x.f V).sp = V.sp ∧ (x.f V).m = V.m ∧ (x.f V).ps = V.ps := by
  cases x with
  | s o => cases o <;> exact ⟨rfl, rfl, rfl⟩
  | v i =>
    simp only [MI.f]
    split <;> exact ⟨rfl, rfl, rfl⟩

theorem kmi_q809l_oai {E : Bool → State} (hR : Run E s₀) (l : List MI) (hok : l.all MI.ok = true)
    (o : Nat) (pcv : BitVec 64) {V : Bool → Vw}
    (hdec : ∀ n (h : n < l.length), decode (word (o + 4 * n)) = some (l[n]).instr)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 * l.length ≤ 0xe000 ∧ 0x197c ≤ o) (h4 : o % 4 = 0)
    (hc : ∀ b, Code (V b).m)
    (hra : ∀ b n, n < l.length → pcv + BitVec.ofNat 64 (4 * n) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (l.foldl (fun V x => x.f V) (V b))
      (pcv + BitVec.ofNat 64 (4 * l.length))) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  induction l generalizing pcv o V with
  | nil => simpa using h
  | cons x l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hok
    have c := MI.cov x hok.1
    have d0 := hdec 0 (by simp)
    rw [show o + 4 * 0 = o from by omega] at d0
    have hs := fun W => MI.sp x W
    refine kpure_q809l hR (fun b => x.f (V b)) pcv (pcv + 4#64) o x.instr (by simpa using d0) hc
      (fun b => by have := hra b 0 (by simp); simpa using this)
      (fun b => MI.exec x hok.1 _ _ _) ?_ ha (by simp at ho; omega) h4 c.2.2 c.1 c.2.1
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
          = pcv + BitVec.ofNat 64 (4 * (x :: l).length) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_cons]; omega
      rw [e]
      simpa using h

end Q794N
end

theorem solution : type_of% @Q794N.kmi_q809l_oai := @Q794N.kmi_q809l_oai

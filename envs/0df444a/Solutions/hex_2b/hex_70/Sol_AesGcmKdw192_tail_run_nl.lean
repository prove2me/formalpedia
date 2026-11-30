-- Prove2me | solution 1 for AesGcmKdw192.tail_run_nl
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:08:24.798551+00:00
-- url     : https://prove2.me/submissions/bf7fce12-e836-41d2-8372-a870df54e4e5

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_b8.hex_9b.Thm_AesGcmFw_Reach_done
import Theorems.hex_2c.hex_60.Thm_AesGcmFw_add_add_ofNat
import Theorems.hex_4e.hex_3b.Thm_AesGcmFw_canRead_slice
import Theorems.hex_d1.hex_31.Thm_AesGcmKdw192_casc1_step
import Theorems.hex_f4.hex_f0.Thm_AesGcmKdw192_casc2_step
import Theorems.hex_4c.hex_b9.Thm_AesGcmKdw192_casc3_step
import Theorems.hex_ec.hex_f0.Thm_AesGcmKdw192_casc4_step
import Theorems.hex_a1.hex_cf.Thm_AesGcmKdw192_casc5_step
import Theorems.hex_b5.hex_a9.Thm_AesGcmKdw192_casc6_step
import Theorems.hex_fa.hex_5d.Thm_AesGcmKdw192_casc7_step
import Theorems.hex_7d.hex_d9.Thm_AesGcmKdw192_ctrBlk_bytes
import Theorems.hex_ad.hex_98.Thm_AesGcmKdw192_ext8_self
import Theorems.hex_eb.hex_2a.Thm_AesGcmKdw192_in_block
import Theorems.hex_3f.hex_fe.Thm_AesGcmKdw192_memAt_write
import Theorems.hex_d9.hex_9d.Thm_AesGcmKdw192_out_of_ks
import Theorems.hex_9e.hex_01.Thm_AesGcmKdw192_tab_read
import Theorems.hex_b5.hex_c4.Thm_AesGcmKdw192_tstart_step
import Theorems.hex_35.hex_04.Thm_AesGcmKdw192_y_length

section
-- module Solutions.AesGcmDebianKdec.Fw.Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Mem64
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

end Arm64
end

section
-- module Solutions.AesGcmDebianKdec.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Ghash.Field
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmFw
open Polynomial


theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1

/-! ## twist -/


/-! ## injectivity -/

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

set_option maxRecDepth 20000 in
theorem eq_of_ι_phi {a b : BitVec 128} (h : ι (phi a) = ι (phi b)) : a = b := by
  apply phi_inj
  rw [AdjoinRoot.mk_eq_mk] at h
  have h128 : Pgcm.natDegree = 128 := natDegree_Pgcm
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree := natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < Pgcm.natDegree := by omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


/-! ## The code side -/


theorem lo_xor (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]
theorem hi_xor (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmFw.hi, hi']

theorem poly_split (v : BitVec 128) : poly v = poly (lo v) + X ^ 64 * poly (hi v) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [lo, hi, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]


end AesGcmGh
end

section
-- module Solutions.AesGcmDebianKdec.Ghash.Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmFw

theorem poly_inj {n : ℕ} {a b : BitVec n} (h : poly a = poly b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_poly] at this
  cases ha : a.getLsbD j <;> cases hb : b.getLsbD j <;> simp_all

/-! ## `polyMul` -/

theorem pm_xor_left (a b c : BitVec 64) : pm (a ^^^ b) c = pm a c ^^^ pm b c := by
  apply poly_inj; simp only [pm, poly_polyMul, poly_xor, add_mul]

/-! ## `montReduce` is linear -/

theorem extract_xor {w : ℕ} (a b : BitVec w) (s n : ℕ) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem append_xor_append {n m : ℕ} (a b : BitVec n) (c d : BitVec m) :
    (a ^^^ b) ++ (c ^^^ d) = (a ++ c) ^^^ (b ++ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem montReduce_xor (P Q : BitVec 256) : montReduce (P ^^^ Q) = montReduce P ^^^ montReduce Q := by
  have p : ∀ a b c, Arm64.polyMul 64 (a ^^^ b) c = Arm64.polyMul 64 a c ^^^ Arm64.polyMul 64 b c :=
    pm_xor_left
  simp only [montReduce, extract_xor, append_xor_append, p]
  ac_rfl

/-! ## The Karatsuba form of a 256-bit product -/

theorem app_congr {n m : ℕ} {a a' : BitVec n} {b b' : BitVec m} (h : a = a') (h' : b = b') :
    a ++ b = a' ++ b' := by rw [h, h']

theorem K_xor (a b c a' b' c' : BitVec 128) :
    K (a ^^^ a') (b ^^^ b') (c ^^^ c') = K a b c ^^^ K a' b' c' := by
  unfold K
  rw [← append_xor_append, ← append_xor_append, ← append_xor_append]
  simp only [lo_xor, hi_xor]
  refine app_congr (app_congr ?_ ?_) (app_congr ?_ ?_) <;> ac_rfl

theorem poly_split256 (a b c d : BitVec 64) :
    poly ((a ++ b) ++ (c ++ d)) =
      poly d + X ^ 64 * poly c + X ^ 128 * poly b + X ^ 192 * poly a := by
  have key : ∀ (n m : ℕ) (u : BitVec n) (v : BitVec m), poly (u ++ v) = poly v + X ^ m * poly u := by
    intro n m u v
    ext j
    rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly]
    simp only [BitVec.getLsbD_append]
    by_cases h : j < m
    · have : ¬ m ≤ j := by omega
      simp [h, this]
    · have h' : m ≤ j := by omega
      simp [h, h', coeff_poly, BitVec.getLsbD_of_ge v j (by omega)]
  rw [key, key, key]
  ring

theorem poly_shiftL (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) (0 : BitVec 256)) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; rw [List.range_zero, List.foldl_nil, show (0 : BitVec 256) = 0#256 from rfl,
                poly_zero]; simp [polyOf]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shiftL b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

theorem clmul_comm (a b : BitVec 128) : clmul a b = clmul b a := by
  apply poly_inj; rw [poly_clmul, poly_clmul, mul_comm]

/-- Karatsuba: the three 64-bit products of `t` and `x` make up `clmul x t`. -/
theorem K_kara (x t : BitVec 128) (a b : BitVec 64) (ha : a = lo t ^^^ hi t) (hb : b = lo x ^^^ hi x) :
    K (pm (lo t) (lo x)) (pm (hi t) (hi x)) (pm a b) = clmul x t := by
  apply poly_inj
  subst ha hb
  rw [poly_clmul, K, poly_split256, poly_split x, poly_split t]
  have h1 := congrArg poly (rfl : pm (lo t) (lo x) = pm (lo t) (lo x))
  have eA : poly (pm (lo t) (lo x)) = poly (lo t) * poly (lo x) := poly_polyMul _ _
  have eB : poly (pm (hi t) (hi x)) = poly (hi t) * poly (hi x) := poly_polyMul _ _
  have eM : poly (pm (lo t ^^^ hi t) (lo x ^^^ hi x)) =
      (poly (lo t) + poly (hi t)) * (poly (lo x) + poly (hi x)) := by
    rw [pm, poly_polyMul, poly_xor, poly_xor]
  generalize pm (lo t) (lo x) = A at *
  generalize pm (hi t) (hi x) = B at *
  generalize pm (lo t ^^^ hi t) (lo x ^^^ hi x) = M at *
  rw [poly_split A] at eA
  rw [poly_split B] at eB
  rw [poly_split M] at eM
  simp only [poly_xor, lo_xor, hi_xor]
  generalize poly (lo A) = a0 at *
  generalize poly (hi A) = a1 at *
  generalize poly (lo B) = b0 at *
  generalize poly (hi B) = b1 at *
  generalize poly (lo M) = m0 at *
  generalize poly (hi M) = m1 at *
  generalize poly (lo x) = x0 at *
  generalize poly (hi x) = x1 at *
  generalize poly (lo t) = t0 at *
  generalize poly (hi t) = t1 at *
  linear_combination (norm := skip) eA * (1 + X ^ 64) + eB * (X ^ 128 + X ^ 64) + eM * X ^ 64
  ring_nf
  simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

/-! ## The field -/

theorem gm_comm (a b : BitVec 128) : Sp80038D.mul a b = Sp80038D.mul b a :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, mul_comm])

theorem gm_assoc (a b c : BitVec 128) :
    Sp80038D.mul (Sp80038D.mul a b) c = Sp80038D.mul a (Sp80038D.mul b c) :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, ι_mul, ι_mul, mul_assoc])

theorem gm_xor_left (a b c : BitVec 128) :
    Sp80038D.mul (a ^^^ b) c = Sp80038D.mul a c ^^^ Sp80038D.mul b c :=
  eq_of_ι_phi (by rw [phi_xor, map_add, ι_mul, ι_mul, ι_mul, phi_xor, map_add, add_mul])

theorem hpow_succ (H : BitVec 128) (k : ℕ) (hk : 1 ≤ k) :
    hpow H (k + 1) = Sp80038D.mul (hpow H k) H := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rfl

/-! ## Products against the twisted table -/

/-- One block against a twisted power. -/
theorem mont_pow (x H : BitVec 128) :
    montReduce (clmul x (twist H)) = Sp80038D.mul x H :=
  AesGcmDebian.montReduce_clmul_twist_eq_mul x H

/-! ## GHASH -/

theorem G_append (H Y : BitVec 128) (a b : List (BitVec 128)) : G H Y (a ++ b) = G H (G H Y a) b := by
  simp [G, List.foldl_append]

end AesGcmGh
end

section
-- module Solutions.AesGcmDebianKdec.Base.Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_getElem (x : List (BitVec 8)) (i : Nat) (hi : i < (chunks16 x).length) :
    (chunks16 x)[i] = (x.drop (16 * i)).take 16 := by
  simp [chunks16]

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

theorem G_agg (H Y a : BitVec 128) (cs : List (BitVec 128)) :
    G H Y (a :: cs) = aggSum H ((Y ^^^ a) :: cs) := by
  induction cs generalizing Y a with
  | nil => simp [G, aggSum, hpow]
  | cons b cs ih =>
    have e : G H Y (a :: b :: cs) = G H (Sp80038D.mul (Y ^^^ a) H) (b :: cs) := rfl
    rw [e, ih]
    simp only [aggSum, List.length_cons]
    rw [gm_xor_left, show hpow H (cs.length + 1 + 1) = Sp80038D.mul H (hpow H (cs.length + 1)) by
      rw [gm_comm]; exact hpow_succ H (cs.length + 1) (by omega), ← gm_assoc, BitVec.xor_assoc]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianKdec.Base.Agg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmKdec

open AesGcmDebian AesGcmFw AesGcmGh Sp80038D

theorem red8_eq (L H M : BitVec 128) : red8 L H M = montReduce (K L H M) := by
  have hz : ∀ i : Nat, (K L H M).extractLsb' (64 * i) 64 = (K L H M).extractLsb' (64 * i) 64 := fun _ => rfl
  generalize hN : M ^^^ L ^^^ H = N
  have e4 : ∀ a b c d : BitVec 64,
      ((a ++ b) ++ (c ++ d)).extractLsb' 0 64 = d ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 64 64 = c ∧
      ((a ++ b) ++ (c ++ d)).extractLsb' 128 64 = b ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 192 64 = a := by
    intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and] <;>
      simp only [BitVec.getLsbD_append]
    · rw [if_pos (by omega), if_pos (by omega), Nat.zero_add]
    · rw [if_pos (by omega), if_neg (by omega), show 64 + i - 64 = i by omega]
    · rw [if_neg (by omega), if_pos (by omega), show 128 + i - (64 + 64) = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), show 192 + i - (64 + 64) - 64 = i by omega]
  have zz := e4 (hi H) (lo H ^^^ hi N) (hi L ^^^ lo N) (lo L)
  have hKdef : K L H M = (hi H ++ (lo H ^^^ hi N)) ++ ((hi L ^^^ lo N) ++ lo L) := by
    unfold K; rw [hN]
  rw [← hKdef] at zz
  obtain ⟨z0, z1, z2, z3⟩ := zz
  unfold red8 montReduce
  simp only [Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    z0, z1, z2, z3, hN]
  show _ = _
  set P := pm (lo L) c64 with hP
  have hP' : Arm64.polyMul 64 (lo L) 0xc200000000000000#64 = P := rfl
  simp only [hP']
  have hT : N ^^^ P ^^^ swap64 L =
      ((lo L ++ (hi L ^^^ lo N)) ^^^ P) ^^^ (hi N ++ 0#64) := by
    unfold swap64
    rw [← hi_lo_self P]
    conv_lhs => rw [← hi_lo_self N]
    have e2 : ∀ a b c d e f : BitVec 64,
        (a ++ b) ^^^ (c ++ d) ^^^ (e ++ f) = (a ^^^ c ^^^ e) ++ (b ^^^ d ^^^ f) := by
      intro a b c d e f
      rw [append_xor_append (a ^^^ c), append_xor_append a]
    refine (e2 _ _ _ _ _ _).trans (Eq.trans ?_ (e2 _ _ _ _ _ _).symm)
    refine app_congr ?_ ?_
    · ac_rfl
    · rw [BitVec.xor_zero]; ac_rfl
  rw [hT]
  generalize (lo L ++ (hi L ^^^ lo N)) ^^^ P = T
  have hlo : lo (T ^^^ (hi N ++ 0#64)) = lo T := by
    rw [lo_xor, lo_append, BitVec.xor_zero]
  have hsw : swap64 (T ^^^ (hi N ++ 0#64)) = swap64 T ^^^ (0#64 ++ hi N) := by
    unfold swap64
    rw [hlo, hi_xor, hi_append, ← append_xor_append, BitVec.xor_zero]
  rw [hlo, hsw]
  have hH : H ^^^ (0#64 ++ hi N) = hi H ++ (lo H ^^^ hi N) := by
    conv_lhs => rw [← hi_lo_self H]
    rw [← append_xor_append, BitVec.xor_zero]
  show H ^^^ pm (lo T) c64 ^^^ (swap64 T ^^^ (0#64 ++ hi N)) =
    pm (lo T) c64 ^^^ swap64 T ^^^ (hi H ++ (lo H ^^^ hi N))
  rw [← hH]
  ac_rfl

theorem montReduce_acc (H : BitVec 128) (cs : List (BitVec 128)) :
    montReduce (K (accL H cs) (accH H cs) (accM H cs)) = aggSum H cs := by
  induction cs with
  | nil =>
    simp only [accL, accH, accM, aggSum]
    have hK : K (0 : BitVec 128) 0 0 = 0#256 := by
      have h := K_xor (0 : BitVec 128) 0 0 0 0 0
      rw [BitVec.xor_self, BitVec.xor_self] at h
      exact h
    rw [hK]
    have h := montReduce_xor 0#256 0#256
    rw [BitVec.xor_self, BitVec.xor_self] at h
    exact h
  | cons c cs ih =>
    simp only [accL, accH, accM, aggSum]
    refine (congrArg montReduce (K_xor _ _ _ _ _ _)).trans ((montReduce_xor _ _).trans ?_)
    refine congrArg₂ (· ^^^ ·) ?_ ih
    have h := K_kara (twist (hpow H (cs.length + 1))) c
      (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) rfl rfl
    exact (congrArg montReduce h).trans
      ((congrArg montReduce (clmul_comm _ _)).trans (mont_pow c (hpow H (cs.length + 1))))

/-- **The kernels' aggregated GHASH.** Reducing the accumulators of the blocks `(Y ⊕ c) :: cs` (with
the powers `H^n … H^1`) gives GHASH continued from `Y` over `c :: cs`. -/
theorem red8_ghash (H Y c : BitVec 128) (cs : List (BitVec 128)) :
    red8 (accL H ((Y ^^^ c) :: cs)) (accH H ((Y ^^^ c) :: cs)) (accM H ((Y ^^^ c) :: cs)) =
      G H Y (c :: cs) := by
  rw [red8_eq, montReduce_acc, G_agg]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

theorem Reach.trans {p : Program} {s : State} {M Q : State → Prop} (h : Reach p s M)
    (hq : ∀ s, M s → Reach p s Q) : Reach p s Q := by
  obtain ⟨sf, hst, h⟩ := h; exact Reach.steps hst (hq _ h)

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmLib.text.patched pl).length = 66656 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    opensslDebianAesGcmText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat + 66656 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) : 66656 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 66656) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 66656 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 66656 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmText.relocAt? off = none) :
    opensslDebianAesGcmText.patchedWord pl off = opensslDebianAesGcmText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 66656)
    (hrel : (opensslDebianAesGcmText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 66656 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_ldr_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldrd_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .D64 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldr_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_str_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.strSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_ld1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_st1 {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (rm vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) d d [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of r rfl rfl (mono_write128 _ _ _)

theorem one_st1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 vt))) :=
    rel_of r rfl rfl (mono_write128 _ _ _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

theorem RdT.perm {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach p s' Q) is s → Reach p s Q
  | [], s, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.steps (Steps.step hstep (Steps.refl _)) ?_
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 66656)
    (hrel : (opensslDebianAesGcmText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach (P pl ex) s' Q) is s) : Reach (P pl ex) s Q := by
  refine reach_chain' is s hg hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.SimApp
/-! `Sim` over an appended instruction list, so the generated chain proofs can be built block by
block (a right-nested term per instruction is slow for LeanInfo). -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64

theorem Sim.append {B : List (BitVec 5)} : ∀ {a b : List Instr} {d d' d'' : BitVec 5 → Nat}
    {acc1 acc2 : List Acc}, Sim B a d d' acc1 → Sim B b d' d'' acc2 →
    Sim B (a ++ b) d d'' (acc1 ++ acc2)
  | [], _, _, _, _, _, _, ⟨e1, e2⟩, h => by subst e1; subst e2; exact h
  | _ :: _, _, _, _, _, _, _, ⟨d1, a1, a2, h1, t, e⟩, h => by
    subst e
    rw [List.cons_append, List.append_assoc]
    exact ⟨d1, a1, a2 ++ _, h1, Sim.append t h, rfl⟩

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.K192.BodyMath
/-! # The main loop body of the 192-bit decrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's input ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 AesGcmFw AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sFin : Slice 48140 wFin := by unfold Slice wFin; decide +kernel
theorem dFin : wFin.map decode = iFin.map some := by decide +kernel
theorem gFin : ∀ i ∈ iFin, Good i := by
  unfold iFin
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eFin : iFin = ((Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) :: (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) :: (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) :: (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) :: (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :: (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) :: (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) :: (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) :: (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) :: (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) :: (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) :: (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) :: (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) :: (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) :: (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) :: (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) :: (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) :: (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x0c#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x0c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) :: (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) :: []) ++ (((Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x11#5 0x0e#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) :: (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5) :: (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x11#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x12#5 0x12#5) :: (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) :: (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x12#5 0x11#5 0x13#5 0x13#5) :: (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) :: (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: [])) := rfl

theorem chainFin (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [16#5, 2#5, 10#5, 3#5] s d (runI iFin s) → d 16#5 = 0 → d 2#5 = 0 → d 10#5 = 0 → d 3#5 = 0 → Q (runI iFin s)) :
    chain Q iFin s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [16#5, 2#5, 10#5, 3#5] iFin (fun _ => 0) d acc ∧ (d 16#5 = 0 ∧ d 2#5 = 0 ∧ d 10#5 = 0 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eFin]
      exact
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_str_off 0x1e#5 0x10#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x14#5 0x03#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_ld1 0x0#2 0x00#5 0x1a#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_st1 0x0#2 0x00#5 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_ldrd_off 0x10#5 0x0a#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      (Sim.cons (one_st1 0x0#2 0x00#5 0x13#5 0x03#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hIv.perm (by decide) | exact hOr.perm (by decide) | exact hO.perm (by decide) | exact hM.perm (by decide) | exact hH.perm (by decide) (by decide) | exact hXi.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2.1 hd.2.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKdw.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKdw

namespace T

open Arm64 AesGcmFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.K192.FinRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Fin`
(function offsets 0x100c to 0x10b8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.FinSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iFin T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iFin s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iFin T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))) := by decide +kernel
theorem out_v0 (s : State) : (runI iFin s).vregs.regs 0#5 =
    (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5)))) := by decide +kernel
theorem out_v12 (s : State) : (runI iFin s).vregs.regs 12#5 =
    (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.rev64 (.ext8 (.xor3 (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.ext8 (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64))))) (.pmull (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.ext8 (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64))))) (.pmull (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iFin s).vregs.regs 19#5 =
    (AesGcmFw.rev64 (ext8 (((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (ext8 ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))))) ^^^ (pmull ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (ext8 ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))))) ^^^ (pmull ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.rev32 (.v 30#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iFin s).vregs.regs 30#5 =
    (rev32s (s.vregs.regs 30#5)) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 9#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iFin s).regs.regs 0#5 =
    (s.regs.regs 9#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.reg 3#5) (.rev64 (.ext8 (.xor3 (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.ext8 (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64))))) (.pmull (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.ext8 (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64))))) (.pmull (.xor3 (.xor (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.v 16#5)) (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5))) (.v 21#5))) (.xor (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 19#5) (.pmull (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))))) (.ext8 (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.and (.v 9#5) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.v 16#5)) (.ext8 (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64)) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.add (.reg 3#5) 0x0000000000000020#64))))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64)))) (.d (.w128 (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5) (.bif (.v 12#5) (.q (.w128 .init (.add (.reg 16#5) 0x0000000000000000#64) (.rev32 (.v 30#5))) (.reg 2#5)) (.insX 0 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))))) (.insX 1 (.csel .LT (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64))) (.lit ((0x040#12).zeroExtend 64)) (.lsrv (.lit (~~~(0#64))) (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))) (.lit (0#64))) (.v 0#5))))) (.add (.reg 10#5) 0x0000000000000000#64))))))) := by decide +kernel
theorem out_mem (s : State) : (runI iFin s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) (s.regs.regs 3#5) (AesGcmFw.rev64 (ext8 (((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (ext8 ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))))) ^^^ (pmull ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (ext8 ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))))) ^^^ (pmull ((((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 16#5) 0 (getSimdLane ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) ^^^ (((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) ^^^ (ext8 ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 ((s.vregs.regs 9#5) &&& (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64)))) (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5) (vbif (s.vregs.regs 12#5) (Memory.read128 (Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))) (s.regs.regs 2#5)) (setLane (setLane (s.vregs.regs 0#5) 1 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)) (0#64))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0 ((((csel64 .LT (((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)) ((0x040#12).zeroExtend 64) (~~~(0#64)) ((~~~(0#64)) >>> (((((0#64) - (((s.regs.regs 1#5) &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64))).toNat % 64)))).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))) .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))))))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.FinSeg
end

section
-- module Solutions.AesGcmDebianKdec.K192.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

theorem revD_eq (d : BitVec 64) : AesGcmFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The register `swap64 (rev64 v)` is the GCM block of the bytes of `v`. -/
theorem swap_rev64 (v : BitVec 128) :
    swap64 (AesGcmFw.rev64 v) = blockOfBytes (leBytes 16 v) := by
  rw [AesGcmKdec.blockOfBytes_leBytes]
  unfold swap64 AesGcmFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

/-! ## The cipher -/

/-! ## The table -/

theorem kara_eq (t : BitVec 128) : kara t = lo t ^^^ hi t := by
  rw [BitVec.xor_comm]; rfl

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem w128_perm (m : Memory) (a b : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm b = m.perm b := by
  simp only [Memory.write128, Memory.write64, Memory.perm_write8']

theorem w128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write128 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write128, Memory.write64,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same'] <;>
    (try (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi', -BitVec.getLsbD_eq_getElem,
      show i < 64 by omega, show 8 + i < 64 by omega, show 16 + i < 64 by omega,
      show 24 + i < 64 by omega, show 32 + i < 64 by omega, show 40 + i < 64 by omega,
      show 48 + i < 64 by omega, show 56 + i < 64 by omega, ← Nat.add_assoc]))

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have e : ∀ n : Memory, (n.read64 a).getLsbD i =
      (n.read8 (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
    intro n
    rw [← read64_byte n a (i / 8) (by omega)]
    simp [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
      -BitVec.getLsbD_eq_getElem]
  rw [e, e, read8_cells (h (i / 8) (by omega))]

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

theorem chunks16_map (l : List (BitVec 8)) (n : Nat) (hl : l.length = 16 * n) :
    chunks16 l = (List.range n).map fun j => (l.drop (16 * j)).take 16 := by
  apply List.ext_getElem
  · rw [AesGcmKdec.chunks16_length l n hl]; simp
  · intro i h1 h2
    rw [AesGcmKdec.chunks16_getElem]; simp

/-! ## The loop branch -/

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmKdw

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

theorem wok_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : WOk m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  exact (wok_write64 _ _ _).trans (wok_write64 _ _ _)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Loop
/-! # The main loop of the 192-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage1 : Slice 47712 wStage1 := by unfold Slice wStage1; decide +kernel
theorem dStage1 : wStage1.map decode = iStage1.map some := by decide +kernel
theorem gStage1 : ∀ i ∈ iStage1, Good i := by
  unfold iStage1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage1 : iStage1 = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x0c#5) :: (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: []) := rfl

theorem chainStage1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage1 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage1 s)) :
    chain Q iStage1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage1 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage1]
      exact
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xe60 to 0xe90) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage1Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v2 : sym.v 2#5 = (.v 2#5) := by decide +kernel
theorem out_v2 (s : State) : (runI iStage1 s).vregs.regs 2#5 =
    (s.vregs.regs 2#5) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.v 3#5) := by decide +kernel
theorem out_v3 (s : State) : (runI iStage1 s).vregs.regs 3#5 =
    (s.vregs.regs 3#5) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iStage1 s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage1 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage1 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage1 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage1 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 1#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage1 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage1 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 25#5)) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage1 s).vregs.regs 17#5 =
    (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 25#5)) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.insE 0 1 (.v 24#5) (.v 18#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage1 s).vregs.regs 18#5 =
    (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (setLane (s.vregs.regs 18#5) 0 (getSimdLane (s.vregs.regs 24#5) 64 1))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 25#5)) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage1 s).vregs.regs 19#5 =
    (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 25#5)) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iStage1 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage1 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iStage1 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iStage1 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iStage1 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage1 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage1 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage1 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage1 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage1 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage1Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage2 : Slice 47760 wStage2 := by unfold Slice wStage2; decide +kernel
theorem dStage2 : wStage2.map decode = iStage2.map some := by decide +kernel
theorem gStage2 : ∀ i ∈ iStage2, Good i := by
  unfold iStage2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage2 : iStage2 = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x0c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: []) := rfl

theorem chainStage2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage2 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage2 s)) :
    chain Q iStage2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage2 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage2]
      exact
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0xe90 to 0xec8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage2Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v3 : sym.v 3#5 = (.v 3#5) := by decide +kernel
theorem out_v3 (s : State) : (runI iStage2 s).vregs.regs 3#5 =
    (s.vregs.regs 3#5) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iStage2 s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage2 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage2 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage2 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage2 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 2#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage2 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 2#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage2 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 23#5))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage2 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 23#5))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.v 24#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage2 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 24#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 23#5))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage2 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 23#5))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iStage2 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage2 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iStage2 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage2 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage2 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage2 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage2 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage2 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage2Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage3 : Slice 47816 wStage3 := by unfold Slice wStage3; decide +kernel
theorem dStage3 : wStage3.map decode = iStage3.map some := by decide +kernel
theorem gStage3 : ∀ i ∈ iStage3, Good i := by
  unfold iStage3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage3 : iStage3 = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) :: (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x0c#5) :: []) := rfl

theorem chainStage3 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage3 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage3 s)) :
    chain Q iStage3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage3 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage3]
      exact
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0xec8 to 0xf04) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage3Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage3 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage3 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage3 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iStage3 s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage3 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage3 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage3 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage3 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 3#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage3 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 3#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage3 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 22#5))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage3 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 22#5))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull2 (.insE 1 0 (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5)))) (.v 21#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage3 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull2 (setLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 1 (getSimdLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 64 0)) (s.vregs.regs 21#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 22#5))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage3 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 22#5))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iStage3 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage3 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage3 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage3 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage3 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage3 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage3 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage3 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage3Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage4 : Slice 47876 wStage4 := by unfold Slice wStage4; decide +kernel
theorem dStage4 : wStage4.map decode = iStage4.map some := by decide +kernel
theorem gStage4 : ∀ i ∈ iStage4, Good i := by
  unfold iStage4
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage4 : iStage4 = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x0c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []) := rfl

theorem chainStage4 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage4 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage4 s)) :
    chain Q iStage4 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage4 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage4]
      exact
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0xf04 to 0xf3c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage4Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage4 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage4 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage4 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage4 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage4 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage4 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage4 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 4#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage4 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 4#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage4 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 20#5))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage4 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 20#5))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.v 21#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage4 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 20#5))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage4 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 20#5))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage4 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage4 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage4 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage4 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage4 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage4 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage4Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage5 : Slice 47932 wStage5 := by unfold Slice wStage5; decide +kernel
theorem dStage5 : wStage5.map decode = iStage5.map some := by decide +kernel
theorem gStage5 : ∀ i ∈ iStage5, Good i := by
  unfold iStage5
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage5 : iStage5 = ((Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) :: (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x0c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) :: (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) :: (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []) := rfl

theorem chainStage5 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage5 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage5 s)) :
    chain Q iStage5 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage5 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage5]
      exact
      ((Sim.cons (one_ldr_off 0x19#5 0x03#5 0x0000000000000070#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x18#5 0x03#5 0x0000000000000060#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0xf3c to 0xf84) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage5Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage5 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage5 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage5 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage5 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage5 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage5 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 5#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage5 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 5#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage5 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64))))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage5 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64))))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull2 (.insE 1 0 (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5)))) (.q (.w128 .init (.reg 2#5) (.v 12#5)) (.add (.reg 3#5) 0x0000000000000060#64)))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage5 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull2 (setLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 1 (getSimdLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 64 0)) (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) ((s.regs.regs 3#5) + 0x0000000000000060#64)))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage5 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64))))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.q (.w128 .init (.reg 2#5) (.v 12#5)) (.add (.reg 3#5) 0x0000000000000060#64)) := by decide +kernel
theorem out_v24 (s : State) : (runI iStage5 s).vregs.regs 24#5 =
    (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) ((s.regs.regs 3#5) + 0x0000000000000060#64)) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage5 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage5 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage5 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage5 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage5 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage5 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage5Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage6 : Slice 48004 wStage6 := by unfold Slice wStage6; decide +kernel
theorem dStage6 : wStage6.map decode = iStage6.map some := by decide +kernel
theorem gStage6 : ∀ i ∈ iStage6, Good i := by
  unfold iStage6
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage6 : iStage6 = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) :: (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x0c#5) :: []) := rfl

theorem chainStage6 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage6 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage6 s)) :
    chain Q iStage6 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage6 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage6]
      exact
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x17#5 0x03#5 0x0000000000000050#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0xf84 to 0xfc4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage6Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage6 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage6 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage6 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage6 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage6 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 6#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage6 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 6#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage6 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage6 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.v 24#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage6 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 24#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage6 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage6 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage6 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage6 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage6 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage6 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage6 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage6Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem sStage7 : Slice 48068 wStage7 := by unfold Slice wStage7; decide +kernel
theorem dStage7 : wStage7.map decode = iStage7.map some := by decide +kernel
theorem gStage7 : ∀ i ∈ iStage7, Good i := by
  unfold iStage7
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eStage7 : iStage7 = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) :: (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) :: (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) :: (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5) :: (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x0c#5) :: (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) :: (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []) := rfl

theorem chainStage7 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage7 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage7 s)) :
    chain Q iStage7 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage7 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eStage7]
      exact
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x16#5 0x03#5 0x0000000000000040#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x15#5 0x03#5 0x0000000000000030#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x0c#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0xfc4 to 0x100c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192.Stage7Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T AesGcmKdw192

theorem sym_ok : (T.run iStage7 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage7 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage7 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v9 : sym.v 9#5 = (.q .init (.reg 0#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage7 s).vregs.regs 9#5 =
    (Memory.read128 s.mem (s.regs.regs 0#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.xor3 (.q .init (.reg 0#5)) (.v 7#5) (.v 29#5)) := by decide +kernel
theorem out_v12 (s : State) : (runI iStage7 s).vregs.regs 12#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 7#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage7 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64))))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage7 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64))))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull2 (.insE 1 0 (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage7 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull2 (setLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 1 (getSimdLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 64 0)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage7 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64))))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.q .init (.add (.reg 3#5) 0x0000000000000030#64)) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage7 s).vregs.regs 21#5 =
    (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage7 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage7 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iStage7 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage7 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage7 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 12#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage7 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmKdw192.Stage7Seg
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunDefs
/-! # The tail of the dec-192 kernel (`+0xbe0 … +0xf28`): definitions and generic lemmas

`KS g m0 v b`: register `v` is the keystream of block `b` up to the last `EOR` with round key 10.
The GHASH of the tail: the blocks `k … N-1` (the first absorbing `acc k`) are multiplied by
`H^r … H^1`; `aL/aH/aM H n cs` are the three accumulators of a prefix `cs` of the entries when `n`
blocks remain after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

theorem ents_succ (g : LG) (k n : Nat) : ents g k (n + 1) = ents g k n ++ [ent g k n] := by
  simp only [ents, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem ents_zero (g : LG) (k : Nat) : ents g k 0 = [] := rfl

theorem aL_snoc (H : BitVec 128) (c : BitVec 128) :
    ∀ (n : Nat) (cs : List (BitVec 128)),
      aL H n (cs ++ [c]) = aL H (n + 1) cs ^^^ pm (lo c) (lo (pw H (n + 1)))
  | n, [] => by simp [aL]
  | n, d :: cs => by
    simp only [List.cons_append, aL, List.length_append, List.length_cons, List.length_nil]
    rw [aL_snoc H c n cs, show n + (cs.length + (0 + 1)) + 1 = n + 1 + cs.length + 1 by omega,
      BitVec.xor_assoc]

theorem aH_snoc (H : BitVec 128) (c : BitVec 128) :
    ∀ (n : Nat) (cs : List (BitVec 128)),
      aH H n (cs ++ [c]) = aH H (n + 1) cs ^^^ pm (hi c) (hi (pw H (n + 1)))
  | n, [] => by simp [aH]
  | n, d :: cs => by
    simp only [List.cons_append, aH, List.length_append, List.length_cons, List.length_nil]
    rw [aH_snoc H c n cs, show n + (cs.length + (0 + 1)) + 1 = n + 1 + cs.length + 1 by omega,
      BitVec.xor_assoc]

theorem aM_snoc (H : BitVec 128) (c : BitVec 128) :
    ∀ (n : Nat) (cs : List (BitVec 128)),
      aM H n (cs ++ [c]) = aM H (n + 1) cs ^^^
        pm (lo c ^^^ hi c) (lo (pw H (n + 1)) ^^^ hi (pw H (n + 1)))
  | n, [] => by simp [aM]
  | n, d :: cs => by
    simp only [List.cons_append, aM, List.length_append, List.length_cons, List.length_nil]
    rw [aM_snoc H c n cs, show n + (cs.length + (0 + 1)) + 1 = n + 1 + cs.length + 1 by omega,
      BitVec.xor_assoc]

theorem aL_zero (H : BitVec 128) :
    ∀ cs : List (BitVec 128), aL H 0 cs = AesGcmKdec.accL H cs
  | [] => rfl
  | c :: cs => by
    simp only [aL, AesGcmKdec.accL, Nat.zero_add, pw, aL_zero H cs]

theorem aH_zero (H : BitVec 128) :
    ∀ cs : List (BitVec 128), aH H 0 cs = AesGcmKdec.accH H cs
  | [] => rfl
  | c :: cs => by
    simp only [aH, AesGcmKdec.accH, Nat.zero_add, pw, aH_zero H cs]

theorem aM_zero (H : BitVec 128) :
    ∀ cs : List (BitVec 128), aM H 0 cs = AesGcmKdec.accM H cs
  | [] => rfl
  | c :: cs => by
    simp only [aM, AesGcmKdec.accM, Nat.zero_add, pw, aM_zero H cs]

/-! ## GHASH over `r` blocks -/

theorem acc_gen {m0 : Memory} {g : LG} (L : Layout g m0) (j r : Nat) (hj : j + r ≤ g.N) :
    G g.H (g.acc j) ((List.range r).map fun i => xb g (j + i)) = g.acc (j + r) := by
  have hy := L.xLen
  unfold LG.acc
  rw [← G_append]
  congr 1
  have e : g.x.take (16 * (j + r)) = g.x.take (16 * j) ++ (g.x.drop (16 * j)).take (16 * r) := by
    rw [show 16 * (j + r) = 16 * j + 16 * r by omega, List.take_add]
  have l1 : (g.x.take (16 * j)).length = 16 * j := by rw [List.length_take]; omega
  have l2 : ((g.x.drop (16 * j)).take (16 * r)).length = 16 * r := by
    rw [List.length_take, List.length_drop]; omega
  rw [e, AesGcmKdec.chunks16_append _ _ j l1, List.map_append, chunks16_map _ r l2, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi'
  have hi8 : i < r := List.mem_range.mp hi'
  rw [Function.comp_apply, xb, inB, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (by omega), Nat.mul_add]

/-- **The tail's GHASH.** Reducing the accumulators of all `r = N - k` entries gives `acc N`. -/
theorem tail_red {m0 : Memory} {g : LG} (L : Layout g m0) (k r : Nat) (hr : 1 ≤ r)
    (hN : k + r = g.N) :
    AesGcmKdec.red8 (aL g.H 0 (ents g k r)) (aH g.H 0 (ents g k r)) (aM g.H 0 (ents g k r)) =
      g.acc g.N := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have e : ents g k (q + 1) = (g.acc k ^^^ xb g k) :: (List.range q).map fun i => xb g (k + 1 + i) := by
    simp only [ents, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ (by simp [ent]) ?_
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, ent, Nat.succ_ne_zero, if_false]
    congr 1; omega
  rw [e, aL_zero, aH_zero, aM_zero, AesGcmKdec.red8_ghash]
  have := acc_gen L k (q + 1) (by omega)
  rw [← hN, ← this, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  congr 1; omega

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunLem
/-! # The tail of the dec-192 kernel: lane algebra and memory lemmas -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

/-! ## Lanes -/

theorem lo_swap (v : BitVec 128) : lo (swap64 v) = hi v := by
  unfold swap64; rw [lo_append]
theorem hi_swap (v : BitVec 128) : hi (swap64 v) = lo v := by
  unfold swap64; rw [hi_append]
theorem swap_swap (v : BitVec 128) : swap64 (swap64 v) = v := by
  unfold swap64; rw [lo_append, hi_append, hi_lo_self]
theorem swap_xor (a b : BitVec 128) : swap64 (a ^^^ b) = swap64 a ^^^ swap64 b := by
  unfold swap64; rw [lo_x, hi_x, app_x]
theorem swap_zero : swap64 0 = 0 := by decide

theorem cst1 (i : Nat) : (18446744073709551615#128).getLsbD i = decide (i < 64) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega
theorem cst2 (i : Nat) :
    (340282366920938463444927863358058659840#128).getLsbD i = decide (64 ≤ i ∧ i < 128) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

theorem lo_setLane0 (d e : BitVec 128) : lo (setLane d 0 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, setLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem hi_setLane1 (d e : BitVec 128) : hi (setLane d 1 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, setLane, hi', show 64 + i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_lane1 (v : BitVec 128) : lo (getSimdLane v 64 1) = hi v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, getSimdLane, hi', show i < 128 by omega, show 64 + i < 128 by omega, cst1, cst2,
    -BitVec.getLsbD_eq_getElem]
theorem lo_lane0 (v : BitVec 128) : lo (getSimdLane v 64 0) = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, getSimdLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_xor8 (a b : BitVec 128) : lo (xor8 a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, xor8, hi', show i < 128 by omega, -BitVec.getLsbD_eq_getElem]

/-- The Karatsuba middle term of the tail (`ins`, `eor .8b`). -/
theorem lo_mid (w x : BitVec 128) :
    lo (xor8 (setLane w 0 (getSimdLane x 64 1)) x) = hi x ^^^ lo x := by
  rw [lo_xor8, lo_setLane0, lo_lane1]

theorem pmull2_sw (e t : BitVec 128) : pmull2 (swap64 e) (ext8 t t) = pm (lo e) (lo t) := by
  rw [pmull2_eq, ext8_self, hi_swap, hi_swap]
theorem pmull_sw (e t : BitVec 128) : pmull (swap64 e) (ext8 t t) = pm (hi e) (hi t) := by
  rw [pmull_eq, ext8_self, lo_swap, lo_swap]

theorem kara_lo (a b : BitVec 128) : lo (kara a ++ kara b) = lo b ^^^ hi b := by
  rw [lo_append, kara_eq]
theorem kara_hi (a b : BitVec 128) : hi (kara a ++ kara b) = lo a ^^^ hi a := by
  rw [hi_append, kara_eq]

/-! ## Memory -/

theorem canRead_perm {m : Memory} {a : BitVec 64} (h : m.canRead a 1 = true) :
    (m.perm a).r = true := by
  simp only [Memory.canRead, Memory.allPerm, Bool.and_eq_true, Bool.and_true] at h
  exact h.1

/-- A 16-byte store makes its bytes readable. -/
theorem readable_w128 {m : Memory} {a : BitVec 64} (v : BitVec 128)
    (hr : ∀ j, j < 16 → (m.perm (a + BitVec.ofNat 64 j)).r = true) :
    Readable (m.write128 a v) a (leBytes 16 v) := by
  intro j hj
  have hj' : j < 16 := by simpa [leBytes] using hj
  have w := w128_in m a v j hj'
  refine ⟨?_, by rw [w128_perm]; exact hr j hj', w.2⟩
  rw [w.1, leBytes_getElem]

/-- Readability survives a store elsewhere. -/
theorem readable_keep {m : Memory} {a b : BitVec 64} {bs : List (BitVec 8)} (v : BitVec 128)
    (h : Readable m a bs) (hd : ∀ j, j < bs.length → ∀ t, t < 16 →
      a + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 t) :
    Readable (m.write128 b v) a bs := by
  intro j hj
  have c : (m.write128 b v).cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j) :=
    w128_cells _ _ _ _ fun t ht => hd j hj t ht
  obtain ⟨h1, h2, h3⟩ := h j hj
  exact ⟨(read8_cells c).trans h1, by rw [w128_perm]; exact h2, (lazy_cells c).trans h3⟩

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunInv
/-! # The tail of the dec-192 kernel: invariants at the cascade and at the stages

`CIn k c s`: at the cascade segment `Casc c` (`c = 1 … 7`), `r = N - k ≤ 8 - c` blocks left,
the first block's input and output in `v9`/`v12`, `c - 1` keystream shifts done.
`SIn k i b s`: at stage `i` (`i = 1 … 7`; `8` is `Fin` at `+0xe7c`), block `b = N - 9 + i` loaded
in `v9` with its output in `v12` (not stored), the blocks `k … b-1` hashed into `v17`/`v19`/`v18`
with the powers `H^(N-k) … H^(N-b+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The current block of a stage as an entry of the tail's GHASH. -/
theorem stage_ent {k b : Nat} (hkb : k ≤ b) {v9 v16 : BitVec 128}
    (h9 : leBytes 16 v9 = inB g b) (h16 : v16 = if b = k then swap64 (g.acc k) else 0) :
    swap64 (AesGcmFw.rev64 v9 ^^^ v16) = ent g k (b - k) := by
  rw [swap_xor, swap_rev64, h9, h16]
  unfold ent
  by_cases h : b = k
  · subst h
    simp only [if_true, Nat.sub_self, swap_swap, xb]
    rw [BitVec.xor_comm]
  · rw [if_neg h, if_neg (by omega), swap_zero, xb, Nat.add_sub_cancel' hkb]
    exact BitVec.xor_zero

/-- **The common step of the stages.** -/
theorem stage_core (L : Layout g m0) {k i b : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) {s s' : State}
    (I : SIn pl ex g m0 k i b s)
    (hrun : s'.status = .Running) (hCL : (P pl ex).CodeLoaded s'.mem)
    (hpc : s'.pc = pl.base + BitVec.ofNat 64 (stOff (i + 1))) (hal : s'.spAligned = true)
    (hsp : s'.sp = s.sp)
    (hx0 : s'.regs.regs 0#5 = s.regs.regs 0#5 + 0x10#64)
    (hx2 : s'.regs.regs 2#5 = s.regs.regs 2#5 + 16#64)
    (hxo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s'.regs.regs r = s.regs.regs r)
    (hm : s'.mem = s.mem.write128 (s.regs.regs 2#5) (s.vregs.regs 12#5))
    (h9 : leBytes 16 (s'.vregs.regs 9#5) = inB g (b + 1))
    (h12 : s'.vregs.regs 12#5 =
      s'.vregs.regs 9#5 ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 29#5)
    (h16 : s'.vregs.regs 16#5 = 0)
    (h17 : s'.vregs.regs 17#5 = (if i = 1 then 0 else s.vregs.regs 17#5) ^^^
      pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H (9 - i))))
    (h19 : s'.vregs.regs 19#5 = (if i = 1 then 0 else s.vregs.regs 19#5) ^^^
      pm (hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (hi (pw g.H (9 - i))))
    (h18 : s'.vregs.regs 18#5 = (if i = 1 then 0 else s.vregs.regs 18#5) ^^^
      pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)) ^^^
          hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H (9 - i)) ^^^ hi (pw g.H (9 - i))))
    (h29 : s'.vregs.regs 29#5 = s.vregs.regs 29#5)
    (h30 : s'.vregs.regs 30#5 = s.vregs.regs 30#5)
    (h31 : s'.vregs.regs 31#5 = s.vregs.regs 31#5)
    (hks : ∀ j, i + 1 ≤ j → j < 8 →
      s'.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 j))
    (htab : TabR g.H (i + 1) s') :
    SIn pl ex g m0 k (i + 1) (b + 1) s' := by
  have hbN : b < g.N := by have := I.hb; omega
  have he := stage_ent I.hkb I.v9 I.v16
  rw [he] at h17 h19 h18
  have hsn : ents g k (b + 1 - k) = ents g k (b - k) ++ [ent g k (b - k)] := by
    rw [show b + 1 - k = (b - k) + 1 by have := I.hkb; omega, ents_succ]
  have e9 : 9 - (i + 1) + 1 = 9 - i := by omega
  have old : ∀ (f : Nat → List (BitVec 128) → BitVec 128) (v : BitVec 128),
      (2 ≤ i → v = f (9 - i) (ents g k (b - k))) → f (9 - i) [] = 0 →
      (if i = 1 then 0 else v) = f (9 - i) (ents g k (b - k)) := by
    intro f v hv h0
    by_cases h : i = 1
    · subst h
      have : b = k := by have := I.hb; have := I.hk8; have := I.hkb; omega
      rw [if_pos rfl, this, Nat.sub_self, ents_zero, h0]
    · rw [if_neg h]; exact hv (by omega)
  refine
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
      hb := by have := I.hb; omega
      hkb := by have := I.hkb; omega
      hk8 := I.hk8
      x0 := by
        rw [hx0, I.x0, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
        congr 2
      x2 := by
        rw [hx2, I.x2, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
        congr 2
      xother := fun r h0 h2 h5 => by rw [hxo r h0 h2]; exact I.xother r h0 h2 h5
      v9 := h9
      v12 := by
        rw [h12, I.v29]
        exact out_of_ks L (by
          have := I.ks i (Nat.le_refl _) (by omega)
          rwa [Nat.sub_self, Nat.add_zero] at this) (by have := I.hb; omega) h9
      v16 := by rw [h16, if_neg (by have := I.hkb; omega)]
      v29 := by rw [h29]; exact I.v29
      ks := fun j hj1 hj2 => by
        rw [hks j hj1 hj2]
        have := I.ks j (by omega) hj2
        rwa [show b + 1 + (j - i) = b + 1 + 1 + (j - (i + 1)) by omega] at this
      a17 := fun _ => by
        rw [h17, old (aL g.H) _ I.a17 rfl, hsn, aL_snoc, e9]
      a19 := fun _ => by
        rw [h19, old (aH g.H) _ I.a19 rfl, hsn, aH_snoc, e9]
      a18 := fun _ => by
        rw [h18, old (aM g.H) _ I.a18 rfl, hsn, aM_snoc, e9]
      tab := htab
      v30 := by rw [h30]; exact I.v30
      v31 := by rw [h31]; exact I.v31
      mem := by
        rw [hm, I.x2]
        exact memAt_write L I.mem hbN _ I.v12 }

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunGo
/-! Generated by `gen_trun/go.py`: `go<Seg>`, `reach<Seg>` also handing over `spAligned`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdw

theorem goStage1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 47712) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage1 s).status = .Running →
      (runI iStage1 s).pc = pl.base + BitVec.ofNat 64 47760 →
      (P pl ex).CodeLoaded (runI iStage1 s).mem → (runI iStage1 s).sp = s.sp → (runI iStage1 s).spAligned = true →
      Mono s.mem (runI iStage1 s).mem → Reach (P pl ex) (runI iStage1 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage1 dStage1 gStage1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage1 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goStage2 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 47760) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage2 s).status = .Running →
      (runI iStage2 s).pc = pl.base + BitVec.ofNat 64 47816 →
      (P pl ex).CodeLoaded (runI iStage2 s).mem → (runI iStage2 s).sp = s.sp → (runI iStage2 s).spAligned = true →
      Mono s.mem (runI iStage2 s).mem → Reach (P pl ex) (runI iStage2 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage2 dStage2 gStage2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage2 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goStage3 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 47816) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage3 s).status = .Running →
      (runI iStage3 s).pc = pl.base + BitVec.ofNat 64 47876 →
      (P pl ex).CodeLoaded (runI iStage3 s).mem → (runI iStage3 s).sp = s.sp → (runI iStage3 s).spAligned = true →
      Mono s.mem (runI iStage3 s).mem → Reach (P pl ex) (runI iStage3 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage3 dStage3 gStage3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage3 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goStage4 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 47876) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage4 s).status = .Running →
      (runI iStage4 s).pc = pl.base + BitVec.ofNat 64 47932 →
      (P pl ex).CodeLoaded (runI iStage4 s).mem → (runI iStage4 s).sp = s.sp → (runI iStage4 s).spAligned = true →
      Mono s.mem (runI iStage4 s).mem → Reach (P pl ex) (runI iStage4 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage4 dStage4 gStage4 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage4 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goStage5 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 47932) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage5 s).status = .Running →
      (runI iStage5 s).pc = pl.base + BitVec.ofNat 64 48004 →
      (P pl ex).CodeLoaded (runI iStage5 s).mem → (runI iStage5 s).sp = s.sp → (runI iStage5 s).spAligned = true →
      Mono s.mem (runI iStage5 s).mem → Reach (P pl ex) (runI iStage5 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage5 dStage5 gStage5 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage5 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goStage6 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48004) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage6 s).status = .Running →
      (runI iStage6 s).pc = pl.base + BitVec.ofNat 64 48068 →
      (P pl ex).CodeLoaded (runI iStage6 s).mem → (runI iStage6 s).sp = s.sp → (runI iStage6 s).spAligned = true →
      Mono s.mem (runI iStage6 s).mem → Reach (P pl ex) (runI iStage6 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage6 dStage6 gStage6 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage6 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goStage7 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48068) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage7 s).status = .Running →
      (runI iStage7 s).pc = pl.base + BitVec.ofNat 64 48140 →
      (P pl ex).CodeLoaded (runI iStage7 s).mem → (runI iStage7 s).sp = s.sp → (runI iStage7 s).spAligned = true →
      Mono s.mem (runI iStage7 s).mem → Reach (P pl ex) (runI iStage7 s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sStage7 dStage7 gStage7 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage7 s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

theorem goFin {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 48140) (hal : s.spAligned = true)
    (hIv : Wr s.mem (baseVal s (some 16#5)) 16)
    (hOr : Rd s.mem (baseVal s (some 2#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hXi : Wr s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iFin s).status = .Running →
      (runI iFin s).pc = pl.base + BitVec.ofNat 64 48312 →
      (P pl ex).CodeLoaded (runI iFin s).mem → (runI iFin s).sp = s.sp → (runI iFin s).spAligned = true →
      Mono s.mem (runI iFin s).mem → Reach (P pl ex) (runI iFin s) Q) :
    Reach (P pl ex) s Q := by
  refine reach_block' hP sFin dFin gFin (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainFin s _ hal hIv hOr hO hM hH hXi (fun _ r _ _ _ _ => fun a b c => h a b c r.sp r.al r.mono)

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSx
/-! # Helpers for the stage proofs of the dec-192 tail -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

theorem zx (x : BitVec 128) : (0 : BitVec 128) ^^^ x = x := BitVec.zero_xor

theorem pmull2_x (X t : BitVec 128) : pmull2 X (ext8 t t) = pm (lo (swap64 X)) (lo t) := by
  rw [← pmull2_sw, swap_swap]
theorem pmull_x (X t : BitVec 128) : pmull X (ext8 t t) = pm (hi (swap64 X)) (hi t) := by
  rw [← pmull_sw, swap_swap]
theorem midA_x (w X key : BitVec 128) :
    pmull (xor8 (setLane w 0 (getSimdLane X 64 1)) X) key =
      pm (lo (swap64 X) ^^^ hi (swap64 X)) (lo key) := by
  rw [pmull_eq, lo_mid, lo_swap, hi_swap]
theorem midB_x (w X key : BitVec 128) :
    pmull2 (setLane (xor8 (setLane w 0 (getSimdLane X 64 1)) X) 1
      (getSimdLane (xor8 (setLane w 0 (getSimdLane X 64 1)) X) 64 0)) key =
      pm (lo (swap64 X) ^^^ hi (swap64 X)) (hi key) := by
  rw [pmull2_eq, hi_setLane1, lo_lane0, lo_mid, lo_swap, hi_swap]
theorem mid1_x (w X v24 v18 : BitVec 128) :
    pmull (xor8 (setLane w 0 (getSimdLane X 64 1)) X) (setLane v18 0 (getSimdLane v24 64 1)) =
      pm (lo (swap64 X) ^^^ hi (swap64 X)) (hi v24) := by
  rw [pmull_eq, lo_mid, lo_swap, hi_swap, lo_setLane0, lo_lane1]

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- Permissions of a stage (input block `b+1`, output block `b`, table). -/
theorem stage_perms (L : Layout g m0) {k i b : Nat} {s : State} (I : SIn pl ex g m0 k i b s)
    (h3 : g.r0 3#5 = g.xiP) (hi7 : i ≤ 7) :
    Rd s.mem (baseVal s (some 0#5)) 16 ∧ Wr s.mem (baseVal s (some 2#5)) 16 ∧
      RdT s.mem (baseVal s (some 3#5)) := by
  have hb := L.bound
  have hN := I.hb
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  refine ⟨fun a len hl => ?_, fun a len hl => ?_, fun a len h1 h2 => ?_⟩
  · show s.mem.canRead (s.regs.regs 0#5 + _) len = true
    rw [I.x0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show s.mem.canWrite (s.regs.regs 2#5 + _) len = true
    rw [I.x2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunFM
/-! # Lemmas for `Fin` (`+0xe7c … +0xf28`) of the dec-192 tail: the byte mask of a whole last
block, the final reduction, the bytes of `Xi` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

/-- The two `mov v0.d[i], x` of the mask. -/
theorem setLane2 (v : BitVec 128) (a b : BitVec 64) :
    setLane (setLane v 1 ((a.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) 0
      ((b.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) = a ++ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [setLane, show (1#128 <<< 64) - 1#128 = 18446744073709551615#128 by decide]
  by_cases h : i < 64
  · simp [h, hi', cst1, cst2, BitVec.getLsbD_append, show ¬ 64 ≤ i by omega,
      -BitVec.getLsbD_eq_getElem]
    rw [BitVec.getLsbD_append, if_pos h]
  · simp [h, hi', cst1, cst2, BitVec.getLsbD_append, show i - 64 < 64 by omega,
      show 64 ≤ i by omega, -BitVec.getLsbD_eq_getElem]
    rw [BitVec.getLsbD_append, if_neg h, decide_eq_true (show i - 64 < 128 by omega)]
    rfl

theorem and_ones (v : BitVec 128) : v &&& ~~~0#128 = v := by
  rw [show ~~~0#128 = BitVec.allOnes 128 by decide, BitVec.and_allOnes]

theorem vbif_ones (d n : BitVec 128) : vbif d n (~~~0#128) = d := by
  simp only [vbif, BitVec.not_not, BitVec.and_zero, BitVec.xor_zero]

/-- `bit_length & 127 = 0` for a whole number of blocks. -/
theorem len_and (N : Nat) : BitVec.ofNat 64 (128 * N) &&& 0x000000000000007f#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x000000000000007f#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- The stored `Xi`: `ext #8` and `rev64` of the reduced block. -/
theorem xi_bytes (Z : BitVec 128) :
    leBytes 16 (AesGcmFw.rev64 (swap64 Z)) = bytesOfBlock Z := by
  unfold leBytes bytesOfBlock
  apply List.map_congr_left
  intro k hk
  have hk : k < 16 := List.mem_range.mp hk
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [AesGcmFw.rev64, revD_eq, byteRev64, swap64, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, lo, hi]
  interval_cases k <;> interval_cases j <;> simp [-BitVec.getLsbD_eq_getElem]

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunFin
/-! # `Fin` (`+0x100c … +0x10b8`) of the dec-192 tail: the last block, `Xi`, `ivec`, `x0`

`hNL` (the output bytes are not lazy-free in `m0`) is NOT in `Layout`: `Fin` loads the 16 bytes
of the last output block (`ld1 {v26.16b}, [x2]` at `+0x1048`) before storing it, and a load of
a lazy-free byte faults. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- A store's effect on a byte depends only on that byte before the store. -/
theorem w8_congr {m m' : Memory} {x : BitVec 64} (h : m.cells x = m'.cells x) (a : BitVec 64)
    (v : BitVec 8) : (m.write8 a v).cells x = (m'.write8 a v).cells x := by
  unfold Memory.write8
  dsimp only
  by_cases e : x = a
  · subst e; simp only [if_true, Memory.rawPerm, h]
  · simp only [e, if_false, h]

theorem w64_congr {m m' : Memory} {x : BitVec 64} (h : m.cells x = m'.cells x) (a : BitVec 64)
    (v : BitVec 64) : (m.write64 a v).cells x = (m'.write64 a v).cells x := by
  unfold Memory.write64
  dsimp only
  exact w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr (w8_congr h _ _)
    _ _) _ _) _ _) _ _) _ _) _ _) _ _

theorem w128_congr {m m' : Memory} {x : BitVec 64} (h : m.cells x = m'.cells x) (a : BitVec 64)
    (v : BitVec 128) : (m.write128 a v).cells x = (m'.write128 a v).cells x := by
  unfold Memory.write128
  dsimp only
  exact w64_congr (w64_congr h _ _) _ _

/-- Two 16-byte stores to disjoint ranges commute. -/
theorem w128_comm (m : Memory) (a b : BitVec 64) (v w : BitVec 128)
    (hd : ∀ i j, i < 16 → j < 16 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write128 a v).write128 b w = (m.write128 b w).write128 a v := by
  apply Memory.ext; funext x
  by_cases hb : ∀ j, j < 16 → x ≠ b + BitVec.ofNat 64 j
  · rw [w128_cells _ _ _ _ hb]
    exact (w128_congr (w128_cells _ _ _ _ hb) a v).symm
  · have ha : ∀ i, i < 16 → x ≠ a + BitVec.ofNat 64 i := by
      intro i hi e
      apply hb
      intro j hj e'
      exact hd i j hi hj (e.symm.trans e')
    rw [w128_cells (m.write128 b w) a x v ha]
    exact w128_congr (w128_cells _ _ _ _ ha) b w

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem fin_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false)
    {k b : Nat} {s : State} (I : SIn pl ex g m0 k 8 b s) :
    Reach (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  have hbd := L.bound
  have hbN : b + 1 = g.N := by have := I.hb; omega
  have hkb := I.hkb
  have xr : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r := I.xother
  have e1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) :=
    (xr _ (by decide) (by decide) (by decide)).trans E.r1
  have e3 : s.regs.regs 3#5 = g.xiP := (xr _ (by decide) (by decide) (by decide)).trans E.r3
  have e9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N) :=
    (xr _ (by decide) (by decide) (by decide)).trans E.r9
  have e10 : s.regs.regs 10#5 = g.cP := (xr _ (by decide) (by decide) (by decide)).trans E.r10
  have e16 : s.regs.regs 16#5 = ivP := (xr _ (by decide) (by decide) (by decide)).trans E.r16
  refine goFin hP s _ I.run I.code I.pc I.al ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a len hl
    show s.mem.canWrite (s.regs.regs 16#5 + _) len = true
    rw [e16]; exact (I.mem.mono _ _).2 (M.ivW a len hl)
  · intro o len hl
    show s.mem.canRead (s.regs.regs 2#5 + _) len = true
    rw [I.x2, add_add_ofNat]
    refine canRead_of fun i hi => ?_
    rw [add_add_ofNat]
    refine ⟨by rw [I.mem.perm]; exact L.outR _ (by omega), ?_⟩
    cases h : s.mem.isLazyFree (g.out + BitVec.ofNat 64 (16 * b + o + i))
    · rfl
    · have := I.mem.wok.lazy _ h
      rw [hNL _ (by omega)] at this
      exact absurd this (by decide)
  · intro a len hl
    show s.mem.canWrite (s.regs.regs 2#5 + _) len = true
    rw [I.x2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · intro a len hl
    show s.mem.canRead (s.regs.regs 10#5 + _) len = true
    rw [e10]; exact (I.mem.mono _ _).1 (L.cR a len hl)
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  · intro a len hl
    show s.mem.canWrite (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).2 (M.xiW a len hl)
  intro hrun hpc hCL hsp hal _
  -- registers
  have hx : ∀ r : BitVec 5, 19 ≤ r.toNat → (runI iFin s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, 19 ≤ r.toNat → decide (FinSeg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r hr
    rw [(FinSeg.agree s).x, of_decide_eq_true (h r hr)]
    simp only [T.A.den]
  have hmask : (runI iFin s).vregs.regs 0#5 = ~~~0#128 := by
    rw [FinSeg.out_v0, e1, len_and, setLane2]
    decide +kernel
  have h12 : (runI iFin s).vregs.regs 12#5 = s.vregs.regs 12#5 := by
    have h := FinSeg.out_v12 s
    rw [← FinSeg.out_v0 s, hmask, vbif_ones] at h
    exact h
  have hmem := FinSeg.out_mem s
  rw [← FinSeg.out_v19 s, ← FinSeg.out_v12 s, ← FinSeg.out_v30 s, h12, e3, e16, I.x2,
    BitVec.add_zero] at hmem
  rw [w128_comm _ ivP _ _ _ (fun i j hi hj e => M.ivD i hi (16 * b + j) (by omega)
      (by rw [e, add_add_ofNat])),
    w128_comm _ ivP _ _ _ (fun i j hi hj e => M.xiv j i hj hi e.symm)] at hmem
  -- the reduction constant and the table entry
  have loC : ∀ u v : BitVec 128, lo (Memory.readSimdSized (Memory.write128 (Memory.write128 s.mem
      (s.regs.regs 16#5 + 0x0000000000000000#64) u) (s.regs.regs 2#5) v)
      .D64 (s.regs.regs 10#5 + 0x0000000000000000#64)) = AesGcmGh.c64 := by
    intro u v
    show lo ((Memory.read64 (Memory.write128 (Memory.write128 s.mem
      (s.regs.regs 16#5 + 0x0000000000000000#64) u) (s.regs.regs 2#5) v)
      (s.regs.regs 10#5 + 0x0000000000000000#64)).zeroExtend 128) = _
    have hr : (Memory.write128 (Memory.write128 s.mem (s.regs.regs 16#5 + 0x0000000000000000#64) u)
        (s.regs.regs 2#5) v).read64 g.cP = m0.read64 g.cP := by
      refine read64_congr fun t ht => ?_
      rw [w128_cells _ _ _ _ fun j hj => ?_, w128_cells _ _ _ _ fun j hj => ?_]
      · exact disj_cells I.mem (by omega) (L.cD t ht)
      · rw [e16, BitVec.add_zero]
        exact M.ivC t j ht hj
      · rw [I.x2, add_add_ofNat]
        exact L.cD t ht _ (by omega)
    rw [BitVec.add_zero (s.regs.regs 10#5), e10, hr, L.cVal]
    decide
  have tr32 : ∀ u : BitVec 128, (Memory.write128 s.mem (s.regs.regs 16#5 + 0x0000000000000000#64) u).read128
      (s.regs.regs 3#5 + 0x0000000000000020#64) = pw g.H 1 := by
    intro u
    have hc : (Memory.write128 s.mem (s.regs.regs 16#5 + 0x0000000000000000#64) u).read128
        (g.xiP + BitVec.ofNat 64 32) = s.mem.read128 (g.xiP + BitVec.ofNat 64 32) := by
      refine read128_congr fun t ht => ?_
      refine w128_cells _ _ _ _ fun j hj => ?_
      rw [e16, BitVec.add_zero, add_add_ofNat]
      exact M.ivT (32 + t) j (by omega) (by omega) hj
    rw [e3, show (0x0000000000000020#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, hc,
      tab_read L I.mem (by omega) 32 (by decide) (by decide)]
    exact L.tab.p1
  -- Xi
  have h19 : (runI iFin s).vregs.regs 19#5 = AesGcmFw.rev64 (swap64 (AesGcmKdec.red8
      (s.vregs.regs 17#5 ^^^ pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H 1)))
      (s.vregs.regs 19#5 ^^^ pm (hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (hi (pw g.H 1)))
      (s.vregs.regs 18#5 ^^^ pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)) ^^^
          hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (s.vregs.regs 21#5))))) := by
    have h := FinSeg.out_v19 s
    rw [← FinSeg.out_v0 s, hmask, and_ones, tr32] at h
    rw [h]
    simp only [pmull_eq, pmull2_eq, lo_mid, loC, ext8_lohi, AesGcmKdec.red8, AesGcmKdec.swap64,
      swap64, lo_x, hi_x, lo_append, hi_append, app_x]
    ac_rfl
  have hZ : AesGcmKdec.red8
      (s.vregs.regs 17#5 ^^^ pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H 1)))
      (s.vregs.regs 19#5 ^^^ pm (hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (hi (pw g.H 1)))
      (s.vregs.regs 18#5 ^^^ pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)) ^^^
          hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (s.vregs.regs 21#5))) = g.acc g.N := by
    rw [stage_ent hkb I.v9 I.v16, I.a17 (by decide), I.a19 (by decide), I.a18 (by decide),
      I.tab.t12 rfl, kara_lo]
    have hsn : ents g k (g.N - k) = ents g k (b - k) ++ [ent g k (b - k)] := by
      rw [show g.N - k = (b - k) + 1 by omega, ents_succ]
    rw [← tail_red L k (g.N - k) (by omega) (by omega), hsn, aL_snoc, aH_snoc, aM_snoc]
  rw [hZ] at h19
  have h30 : (runI iFin s).vregs.regs 30#5 = ctrBlk g.c0 g.N := by
    rw [FinSeg.out_v30, I.v30]; rfl
  have hx0 : (runI iFin s).regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N) := by
    rw [FinSeg.out_x0, e9]
  -- memory
  have M1 := memAt_write L I.mem (by omega) _ I.v12
  rw [hbN] at M1
  generalize runI iFin s = s' at hrun hpc hCL hsp hal hx hx0 h12 hmem h19 h30 ⊢
  have permr : ∀ (a : BitVec 64), Rd m0 a 16 → ∀ j, j < 16 →
      ((s.mem.write128 (g.out + BitVec.ofNat 64 (16 * b)) (s.vregs.regs 12#5)).perm
        (a + BitVec.ofNat 64 j)).r = true := by
    intro a h j hj
    rw [M1.perm]
    exact canRead_perm (h j 1 (by omega))
  have hxi := readable_w128 (s'.vregs.regs 19#5) (permr _ M.xiR)
  have hiv := readable_w128 (m := (s.mem.write128 (g.out + BitVec.ofNat 64 (16 * b))
      (s.vregs.regs 12#5)).write128 g.xiP (s'.vregs.regs 19#5)) (a := ivP) (s'.vregs.regs 30#5)
    (fun j hj => by rw [w128_perm]; exact permr _ M.ivR j hj)
  have hy := y_length L
  have xiv : ∀ j, j < 16 → ∀ t, t < 16 → g.xiP + BitVec.ofNat 64 j ≠ ivP + BitVec.ofNat 64 t :=
    fun j hj t ht => M.xiv j t hj ht
  refine Reach.done
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
      x0 := hx0
      hi := fun r hr => by
        rw [hx r hr, xr r (by intro h; subst h; simp at hr) (by intro h; subst h; simp at hr)
          (by intro h; subst h; simp at hr)]
        exact E.hi r hr
      frame := fun a ho hxi' hiv' => by
        rw [hmem, w128_cells _ _ _ _ fun j hj => hiv' j hj, w128_cells _ _ _ _ fun j hj => hxi' j hj]
        exact M1.frame a ho
      perm := fun a => by rw [hmem, w128_perm, w128_perm]; exact M1.perm a
      wok := by rw [hmem]; exact (M1.wok.trans (wok_write128 _ _ _)).trans (wok_write128 _ _ _)
      out := by
        rw [hmem]
        have w := M1.written
        rw [List.take_of_length_le (by omega)] at w
        refine readable_keep _ (readable_keep _ w fun j hj t ht => ?_) fun j hj t ht => ?_
        · exact fun e => M.xiD t ht j (by omega) e.symm
        · exact fun e => M.ivD t ht j (by omega) e.symm
      xi := by
        rw [hmem]
        have e := xi_bytes (g.acc g.N)
        rw [← h19] at e
        rw [← e]
        exact readable_keep _ hxi fun j hj t ht => xiv j (by simpa [leBytes] using hj) t ht
      iv := by
        rw [hmem, ← L.c0_iv, ← ctrBlk_bytes, ← h30]
        exact hiv }

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt1
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage1_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 1 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 2 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage1 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage1 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage1Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage1Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage1Seg.out_x0 s) (Stage1Seg.out_x2 s) hx (Stage1Seg.out_mem s) ?_ ?_ (Stage1Seg.out_v16 s)
    ?_ ?_ ?_ (Stage1Seg.out_v29 s) (Stage1Seg.out_v30 s) (Stage1Seg.out_v31 s) ?_ ?_)
  · rw [Stage1Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage1Seg.out_v12, Stage1Seg.out_v9]
  · rw [Stage1Seg.out_v17, I.tab.t8 (by decide), pmull2_x, if_pos rfl, zx]
  · rw [Stage1Seg.out_v19, I.tab.t8 (by decide), pmull_x, if_pos rfl, zx]
  · rw [Stage1Seg.out_v18, mid1_x, I.tab.t78 (by decide), kara_hi, if_pos rfl, zx]
  · intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl | rfl | rfl : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      omega
    · exact Stage1Seg.out_v2 s
    · exact Stage1Seg.out_v3 s
    · exact Stage1Seg.out_v4 s
    · exact Stage1Seg.out_v5 s
    · exact Stage1Seg.out_v6 s
    · exact Stage1Seg.out_v7 s
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
      fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [Stage1Seg.out_v24]; exact I.tab.t78 (by decide)
    · rw [Stage1Seg.out_v23]; exact I.tab.t7 (by decide)
    · rw [Stage1Seg.out_v22]; exact I.tab.t6 (by decide)
    · rw [Stage1Seg.out_v21]; exact I.tab.t56 (by decide)
    · rw [Stage1Seg.out_v20]; exact I.tab.t5 (by decide)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt2
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage2_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 2 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 3 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  have M1 := memAt_write L I.mem (by omega : b < g.N) _ I.v12
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have tr : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)).read128
        (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3, I.x2]
    exact tab_read L M1 (by omega) o h1 h2
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage2 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage2 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage2Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage2Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage2Seg.out_x0 s) (Stage2Seg.out_x2 s) hx (Stage2Seg.out_mem s) ?_ ?_ (Stage2Seg.out_v16 s)
    ?_ ?_ ?_ (Stage2Seg.out_v29 s) (Stage2Seg.out_v30 s) (Stage2Seg.out_v31 s) ?_ ?_)
  · rw [Stage2Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage2Seg.out_v12, Stage2Seg.out_v9]
  · rw [Stage2Seg.out_v17, I.tab.t7 (by decide), pmull2_x, if_neg (by decide)]
    try rfl
  · rw [Stage2Seg.out_v19, I.tab.t7 (by decide), pmull_x, if_neg (by decide)]
    try rfl
  · rw [Stage2Seg.out_v18, midA_x, I.tab.t78 (by decide), kara_lo, if_neg (by decide)]
    try rfl
  · intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl | rfl : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      omega
    · exact Stage2Seg.out_v3 s
    · exact Stage2Seg.out_v4 s
    · exact Stage2Seg.out_v5 s
    · exact Stage2Seg.out_v6 s
    · exact Stage2Seg.out_v7 s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_, fun _ => ?_, fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [Stage2Seg.out_v22]; exact I.tab.t6 (by decide)
    · rw [Stage2Seg.out_v21]; exact I.tab.t56 (by decide)
    · rw [Stage2Seg.out_v20]; exact I.tab.t5 (by decide)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt3
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage3_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 3 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 4 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  have M1 := memAt_write L I.mem (by omega : b < g.N) _ I.v12
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have tr : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)).read128
        (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3, I.x2]
    exact tab_read L M1 (by omega) o h1 h2
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage3 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage3 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage3Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage3Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage3Seg.out_x0 s) (Stage3Seg.out_x2 s) hx (Stage3Seg.out_mem s) ?_ ?_ (Stage3Seg.out_v16 s)
    ?_ ?_ ?_ (Stage3Seg.out_v29 s) (Stage3Seg.out_v30 s) (Stage3Seg.out_v31 s) ?_ ?_)
  · rw [Stage3Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage3Seg.out_v12, Stage3Seg.out_v9]
  · rw [Stage3Seg.out_v17, I.tab.t6 (by decide), pmull2_x, if_neg (by decide)]
    try rfl
  · rw [Stage3Seg.out_v19, I.tab.t6 (by decide), pmull_x, if_neg (by decide)]
    try rfl
  · rw [Stage3Seg.out_v18, midB_x, I.tab.t56 (by decide), kara_hi, if_neg (by decide)]
    try rfl
  · intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      omega
    · exact Stage3Seg.out_v4 s
    · exact Stage3Seg.out_v5 s
    · exact Stage3Seg.out_v6 s
    · exact Stage3Seg.out_v7 s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_, fun _ => ?_, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [Stage3Seg.out_v21]; exact I.tab.t56 (by decide)
    · rw [Stage3Seg.out_v20]; exact I.tab.t5 (by decide)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt4
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage4_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 4 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 5 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  have M1 := memAt_write L I.mem (by omega : b < g.N) _ I.v12
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have tr : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)).read128
        (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3, I.x2]
    exact tab_read L M1 (by omega) o h1 h2
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage4 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage4 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage4Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage4Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage4Seg.out_x0 s) (Stage4Seg.out_x2 s) hx (Stage4Seg.out_mem s) ?_ ?_ (Stage4Seg.out_v16 s)
    ?_ ?_ ?_ (Stage4Seg.out_v29 s) (Stage4Seg.out_v30 s) (Stage4Seg.out_v31 s) ?_ ?_)
  · rw [Stage4Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage4Seg.out_v12, Stage4Seg.out_v9]
  · rw [Stage4Seg.out_v17, I.tab.t5 (by decide), pmull2_x, if_neg (by decide)]
    try rfl
  · rw [Stage4Seg.out_v19, I.tab.t5 (by decide), pmull_x, if_neg (by decide)]
    try rfl
  · rw [Stage4Seg.out_v18, midA_x, I.tab.t56 (by decide), kara_lo, if_neg (by decide)]
    try rfl
  · intro j hj1 hj2
    obtain rfl | rfl | rfl : j = 5 ∨ j = 6 ∨ j = 7 := by
      omega
    · exact Stage4Seg.out_v5 s
    · exact Stage4Seg.out_v6 s
    · exact Stage4Seg.out_v7 s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt5
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage5_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 5 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 6 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have tr : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3]
    exact tab_read L I.mem (by omega) o h1 h2
  have M1 := memAt_write L I.mem (by omega : b < g.N) _ I.v12
  have trw : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)).read128
        (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3, I.x2]
    exact tab_read L M1 (by omega) o h1 h2
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage5 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage5 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage5Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage5Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage5Seg.out_x0 s) (Stage5Seg.out_x2 s) hx (Stage5Seg.out_mem s) ?_ ?_ (Stage5Seg.out_v16 s)
    ?_ ?_ ?_ (Stage5Seg.out_v29 s) (Stage5Seg.out_v30 s) (Stage5Seg.out_v31 s) ?_ ?_)

  · rw [Stage5Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage5Seg.out_v12, Stage5Seg.out_v9]
  · first
      | (rw [Stage5Seg.out_v17, tr 112 (by decide) (by decide), (L.tab.p4 : m0.read128 (g.xiP + BitVec.ofNat 64 112) = pw g.H 4), pmull2_x, if_neg (by decide)]; try rfl; done)
      | (rw [Stage5Seg.out_v17, trw 112 (by decide) (by decide), (L.tab.p4 : m0.read128 (g.xiP + BitVec.ofNat 64 112) = pw g.H 4), pmull2_x, if_neg (by decide)]; try rfl; done)
  · first
      | (rw [Stage5Seg.out_v19, tr 112 (by decide) (by decide), (L.tab.p4 : m0.read128 (g.xiP + BitVec.ofNat 64 112) = pw g.H 4), pmull_x, if_neg (by decide)]; try rfl; done)
      | (rw [Stage5Seg.out_v19, trw 112 (by decide) (by decide), (L.tab.p4 : m0.read128 (g.xiP + BitVec.ofNat 64 112) = pw g.H 4), pmull_x, if_neg (by decide)]; try rfl; done)
  · first
      | (rw [Stage5Seg.out_v18, midB_x, tr 96 (by decide) (by decide), (L.tab.k34 : m0.read128 (g.xiP + BitVec.ofNat 64 96) = _), kara_hi, if_neg (by decide)]; try rfl; done)
      | (rw [Stage5Seg.out_v18, midB_x, trw 96 (by decide) (by decide), (L.tab.k34 : m0.read128 (g.xiP + BitVec.ofNat 64 96) = _), kara_hi, if_neg (by decide)]; try rfl; done)
  · intro j hj1 hj2
    obtain rfl | rfl : j = 6 ∨ j = 7 := by
      omega
    · exact Stage5Seg.out_v6 s
    · exact Stage5Seg.out_v7 s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_, fun h => absurd h (by decide)⟩
    · first
        | (rw [Stage5Seg.out_v24, tr 96 (by decide) (by decide)]; exact L.tab.k34)
        | (rw [Stage5Seg.out_v24, trw 96 (by decide) (by decide)]; exact L.tab.k34)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt6
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage6_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 6 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 7 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have tr : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3]
    exact tab_read L I.mem (by omega) o h1 h2
  have M1 := memAt_write L I.mem (by omega : b < g.N) _ I.v12
  have trw : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)).read128
        (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3, I.x2]
    exact tab_read L M1 (by omega) o h1 h2
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage6 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage6 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage6Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage6Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage6Seg.out_x0 s) (Stage6Seg.out_x2 s) hx (Stage6Seg.out_mem s) ?_ ?_ (Stage6Seg.out_v16 s)
    ?_ ?_ ?_ (Stage6Seg.out_v29 s) (Stage6Seg.out_v30 s) (Stage6Seg.out_v31 s) ?_ ?_)

  · rw [Stage6Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage6Seg.out_v12, Stage6Seg.out_v9]
  · first
      | (rw [Stage6Seg.out_v17, tr 80 (by decide) (by decide), (L.tab.p3 : m0.read128 (g.xiP + BitVec.ofNat 64 80) = pw g.H 3), pmull2_x, if_neg (by decide)]; try rfl; done)
      | (rw [Stage6Seg.out_v17, trw 80 (by decide) (by decide), (L.tab.p3 : m0.read128 (g.xiP + BitVec.ofNat 64 80) = pw g.H 3), pmull2_x, if_neg (by decide)]; try rfl; done)
  · first
      | (rw [Stage6Seg.out_v19, tr 80 (by decide) (by decide), (L.tab.p3 : m0.read128 (g.xiP + BitVec.ofNat 64 80) = pw g.H 3), pmull_x, if_neg (by decide)]; try rfl; done)
      | (rw [Stage6Seg.out_v19, trw 80 (by decide) (by decide), (L.tab.p3 : m0.read128 (g.xiP + BitVec.ofNat 64 80) = pw g.H 3), pmull_x, if_neg (by decide)]; try rfl; done)
  · rw [Stage6Seg.out_v18, midA_x, I.tab.t34 (by decide), kara_lo, if_neg (by decide)]
    try rfl
  · intro j hj1 hj2
    obtain rfl : j = 7 := by omega
    exact Stage6Seg.out_v7 s
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRunSt7
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem stage7_step (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0)
    (h3 : g.r0 3#5 = g.xiP) {k b : Nat} {s : State} (I : SIn pl ex g m0 k 7 b s) :
    Reach (P pl ex) s (SIn pl ex g m0 k 8 (b + 1)) := by
  have hbN : b + 1 < g.N := by have := I.hb; omega
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide) (by decide)).trans h3
  have tr : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3]
    exact tab_read L I.mem (by omega) o h1 h2
  have M1 := memAt_write L I.mem (by omega : b < g.N) _ I.v12
  have trw : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 12#5)).read128
        (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3, I.x2]
    exact tab_read L M1 (by omega) o h1 h2
  obtain ⟨pI, pO, pH⟩ := stage_perms L I h3 (by decide)
  refine goStage7 hP s _ I.run I.code I.pc I.al pI pO pH ?_
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → (runI iStage7 s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → decide (Stage7Seg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h2
    rw [(Stage7Seg.agree s).x, of_decide_eq_true (h r h0 h2)]
    simp only [T.A.den]
  refine Reach.done (stage_core L (by decide) (by decide) I hrun hCL hpc hal hsp
    (Stage7Seg.out_x0 s) (Stage7Seg.out_x2 s) hx (Stage7Seg.out_mem s) ?_ ?_ (Stage7Seg.out_v16 s)
    ?_ ?_ ?_ (Stage7Seg.out_v29 s) (Stage7Seg.out_v30 s) (Stage7Seg.out_v31 s) ?_ ?_)

  · rw [Stage7Seg.out_v9, I.x0]
    exact in_block L I.mem (b + 1) (by omega) hbN
  · rw [Stage7Seg.out_v12, Stage7Seg.out_v9]
  · first
      | (rw [Stage7Seg.out_v17, tr 64 (by decide) (by decide), (L.tab.p2 : m0.read128 (g.xiP + BitVec.ofNat 64 64) = pw g.H 2), pmull2_x, if_neg (by decide)]; try rfl; done)
      | (rw [Stage7Seg.out_v17, trw 64 (by decide) (by decide), (L.tab.p2 : m0.read128 (g.xiP + BitVec.ofNat 64 64) = pw g.H 2), pmull2_x, if_neg (by decide)]; try rfl; done)
  · first
      | (rw [Stage7Seg.out_v19, tr 64 (by decide) (by decide), (L.tab.p2 : m0.read128 (g.xiP + BitVec.ofNat 64 64) = pw g.H 2), pmull_x, if_neg (by decide)]; try rfl; done)
      | (rw [Stage7Seg.out_v19, trw 64 (by decide) (by decide), (L.tab.p2 : m0.read128 (g.xiP + BitVec.ofNat 64 64) = pw g.H 2), pmull_x, if_neg (by decide)]; try rfl; done)
  · first
      | (rw [Stage7Seg.out_v18, midB_x, tr 48 (by decide) (by decide), (L.tab.k12 : m0.read128 (g.xiP + BitVec.ofNat 64 48) = _), kara_hi, if_neg (by decide)]; try rfl; done)
      | (rw [Stage7Seg.out_v18, midB_x, trw 48 (by decide) (by decide), (L.tab.k12 : m0.read128 (g.xiP + BitVec.ofNat 64 48) = _), kara_hi, if_neg (by decide)]; try rfl; done)
  · intro j hj1 hj2
    omega
  · refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_⟩
    · first
        | (rw [Stage7Seg.out_v21, tr 48 (by decide) (by decide)]; exact L.tab.k12)
        | (rw [Stage7Seg.out_v21, trw 48 (by decide) (by decide)]; exact L.tab.k12)

end

end AesGcmKdw192
end

section
-- module Solutions.AesGcmDebianKdec.K192.TRun
/-! # The tail of the dec-192 kernel, `+0xbe0 … +0xf28`

`TStart`, then the cascade `Casc1 … Casc(8-r)` (`r = N - k` blocks left), the stages
`Stage(9-r) … Stage7` and `Fin`.

**Interface issue.** The stub `tail_run` is not provable as stated: `Fin` loads the last output
block (`ld1 {v26.16b}, [x2]` at `+0xe94`, the bytes that `bif` would keep for a partial block)
before storing it, and `Layout` gives only `outR` (permission `r`) and `outW` for the output, not
that its bytes are not lazy-free (`canRead` needs both). With separate buffers and the last
output block lazy-free in `m0`, every hypothesis holds and the load faults. `tail_run_nl` proves
the statement with the extra hypothesis `hNL` (e.g. a `Layout` field
`outNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197 AesGcmKdw

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **Tail** `+0xbe0 … +0xf28`, `1 ≤ N - k ≤ 8`, the output not lazy-free. -/
theorem tail_run_nl_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R) {s : State} {k : Nat}
    (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8)
    (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false) :
    Reach (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  have h3 := E.r3
  have r8 : ∀ {b t}, SIn pl ex g m0 k 8 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => fin_step hP L M E hNL It
  have r7 : ∀ {b t}, SIn pl ex g m0 k 7 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage7_step hP L h3 It) fun _ It' => r8 It'
  have r6 : ∀ {b t}, SIn pl ex g m0 k 6 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage6_step hP L h3 It) fun _ It' => r7 It'
  have r5 : ∀ {b t}, SIn pl ex g m0 k 5 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage5_step hP L h3 It) fun _ It' => r6 It'
  have r4 : ∀ {b t}, SIn pl ex g m0 k 4 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage4_step hP L h3 It) fun _ It' => r5 It'
  have r3 : ∀ {b t}, SIn pl ex g m0 k 3 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage3_step hP L h3 It) fun _ It' => r4 It'
  have r2 : ∀ {b t}, SIn pl ex g m0 k 2 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage2_step hP L h3 It) fun _ It' => r3 It'
  have r1 : ∀ {b t}, SIn pl ex g m0 k 1 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage1_step hP L h3 It) fun _ It' => r2 It'
  have c7 : ∀ {t}, CIn pl ex g m0 k 7 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc7_step hP L h3 It) fun _ It' => r8 It'
  have c6 : ∀ {t}, CIn pl ex g m0 k 6 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc6_step hP L h3 It) fun _ h => h.elim r7 c7
  have c5 : ∀ {t}, CIn pl ex g m0 k 5 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc5_step hP L h3 It) fun _ h => h.elim r6 c6
  have c4 : ∀ {t}, CIn pl ex g m0 k 4 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc4_step hP L h3 It) fun _ h => h.elim r5 c5
  have c3 : ∀ {t}, CIn pl ex g m0 k 3 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc3_step hP L h3 It) fun _ h => h.elim r4 c4
  have c2 : ∀ {t}, CIn pl ex g m0 k 2 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc2_step hP L h3 It) fun _ h => h.elim r3 c3
  have c1 : ∀ {t}, CIn pl ex g m0 k 1 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc1_step hP L h3 It) fun _ h => h.elim r2 c2
  exact Reach.trans (tstart_step hP L E I hk1 hk2) fun _ h => h.elim r1 c1

end

end AesGcmKdw192
end

theorem solution : type_of% @AesGcmKdw192.tail_run_nl_oai := @AesGcmKdw192.tail_run_nl_oai

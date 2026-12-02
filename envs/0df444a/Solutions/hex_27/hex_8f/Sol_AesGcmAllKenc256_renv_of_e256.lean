-- Prove2me | solution 1 for AesGcmAllKenc256.renv_of_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:56.444046+00:00
-- url     : https://prove2.me/submissions/0b029fa5-7e3c-4678-8dd6-645a79256ea8

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001
import Theorems.hex_1c.hex_bd.Thm_AesGcmAllKenc256_head_regs_e256
import Theorems.hex_45.hex_ac.Thm_AesGcmAllKenc256_head_x_e256

section
-- module Solutions.AesGcmKencD256.AllKenc256_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through thirteen AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 14 in `v28`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## Small facts -/

theorem fr_mask128 (x : BitVec 64) : x &&& 0xffffffffffffff80#64 = (x >>> 7) <<< 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

/-- `x5 - x0 = (len - 1) & ~127`, the offset of the last full batch. -/
theorem fr_end_ptr (N : Nat) (h1 : 1 ≤ N) (h2 : 16 * N ≤ 2 ^ 36) :
    (BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64)) &&& 0xffffffffffffff80#64 =
      BitVec.ofNat 64 (128 * ((N - 1) / 8)) := by
  have e : BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64) =
      BitVec.ofNat 64 (16 * N - 1) := by
    rw [show ((0x001#12).zeroExtend 64) = BitVec.ofNat 64 1 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, fr_mask128]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

/-! ## `Head` -/

/-! ## `Load` -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Front
/-! # Front `+0x2c` to the loop (`+0x390`), the prepretail (`+0x7f8`) or the tail (`+0xbe0`)

`Head` (`+0x2c … +0x31c`), `b.ge` at `+0x31c` (taken iff `N ≤ 8`, i.e. `B = 0`), `Load`
(`+0x320 … +0x38c`), `b.ge` at `+0x38c` (taken iff `B = 1`).  The register file `g.r0` of the
conclusion is the one at the target; between `+0x2c` and there only `x0`, `x2`, `x4`, `x5`, `x10`
and `x15` change. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The registers of the conclusion, from any register file agreeing with the one after `Head`
outside `x0`, `x2`. -/
theorem renv_of_e256_oai {ivP : BitVec 64} (L : Layout g m0) (hN : 1 ≤ g.N) (s : State) (hsp : s.sp = g.sp0)
    (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h3 : s.regs.regs 3#5 = g.xiP) (h8 : s.regs.regs 8#5 = g.keyP)
    (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N)) (h16 : s.regs.regs 16#5 = ivP)
    (R : BitVec 5 → BitVec 64) (hR : ∀ r, r ≠ 0#5 → r ≠ 2#5 → R r = (runI iHead s).regs.regs r) :
    REnv { g with r0 := R } ivP s.regs.regs := by
  have hb := L.bound
  obtain ⟨x4, x5, x10, -⟩ := head_regs_e256 s
  have hx := head_x_e256 s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show R 1#5 = _
    rw [hR _ (by decide) (by decide), hx _ (by decide) (by decide) (by decide) (by decide), h1]
  · show R 3#5 = _
    rw [hR _ (by decide) (by decide), hx _ (by decide) (by decide) (by decide) (by decide), h3]
  · show R 4#5 = _
    rw [hR _ (by decide) (by decide), x4, h0, h1]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · show R 5#5 = _
    rw [hR _ (by decide) (by decide), x5, h0, h9, fr_end_ptr g.N hN hb, BitVec.add_comm]
    rfl
  · show R 8#5 = _
    rw [hR _ (by decide) (by decide), hx _ (by decide) (by decide) (by decide) (by decide), h8]
  · show R 9#5 = _
    rw [hR _ (by decide) (by decide), hx _ (by decide) (by decide) (by decide) (by decide), h9]
  · show R 10#5 = _
    rw [hR _ (by decide) (by decide), x10, hsp, hcP]
    rfl
  · show R 16#5 = _
    rw [hR _ (by decide) (by decide), hx _ (by decide) (by decide) (by decide) (by decide), h16]
  · intro r hr
    show R r = _
    have ne : ∀ q : BitVec 5, q.toNat < 19 → r ≠ q := fun q hq e => by rw [e] at hr; omega
    rw [hR _ (ne _ (by decide)) (ne _ (by decide)),
      hx _ (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide)) (ne _ (by decide))]

end

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.renv_of_e256_oai := @AesGcmAllKenc256.renv_of_e256_oai

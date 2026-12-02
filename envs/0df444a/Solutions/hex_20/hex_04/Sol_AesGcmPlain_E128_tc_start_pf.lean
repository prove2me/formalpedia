-- Prove2me | solution 1 for AesGcmPlain.E128.tc_start_pf
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:09:34.116154+00:00
-- url     : https://prove2.me/submissions/fa6d0d2a-2596-49f9-9f14-4798fb8fbe9d

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000
import Theorems.hex_2a.hex_3a.Thm_AesGcmPlain_E128_out_block_pf

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.E128.Tail
/-! # The tail of the enc-128 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing block `N - m` (`C3`, `C2`, `C1` or `F1`): that block in `v5`,
the AES states of the later ones in `v(4 - m + i)`, `v8` the accumulator for the first tail block
(else `0`), the Karatsuba sums of the tail blocks before it in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem hl_self (g : LG) (k : Nat) : hl g k k = [] := by simp [hl, xorHead]

end

end AesGcmPlain.E128
end

section
-- module Solutions.AesGcmDebianAllPlainE.E128.TailRun
/-! # The segments of the enc-128 tail -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

/-- The tail's entry (`T0` and the `T`-cascade) in the abstract: from `TailIn k` to `TC k r`. -/
theorem tc_start_pf_oai (L : Layout g m0) (E : REnv g m0 R) {s u : State} {k r : Nat}
    (I : TailIn pl ex g m0 k s) (hr : g.N - k = r)
    (hpc : u.pc = pl.base + BitVec.ofNat 64 (tcPc r)) (hrun : u.status = .Running)
    (hCL : (P pl ex).CodeLoaded u.mem) (hal : u.spAligned = true) (hsp : u.sp = s.sp)
    (hx0 : u.regs.regs 0#5 = s.regs.regs 0#5 + 16#64) (hx2 : u.regs.regs 2#5 = s.regs.regs 2#5)
    (hx12 : u.regs.regs 12#5 = cnt (hi g.c0) g.N)
    (hxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → u.regs.regs q = s.regs.regs q)
    (hv5 : u.vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5) ^^^ kx s ^^^ s.vregs.regs 0#5)
    (haes : ∀ i, 1 ≤ i → i < r →
      u.vregs.regs (BitVec.ofNat 5 (4 - r + i)) = s.vregs.regs (BitVec.ofNat 5 i))
    (hv8 : u.vregs.regs 8#5 = swap64 (s.vregs.regs 11#5))
    (hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → u.vregs.regs q = s.vregs.regs q)
    (hacc : r ≠ 4 → u.vregs.regs 9#5 = 0 ∧ u.vregs.regs 10#5 = 0 ∧ u.vregs.regs 11#5 = 0)
    (hmem : u.mem = s.mem) : TC pl ex g m0 k r u := by
  have hb := L.bound
  have kN := I.kN
  have Nk := I.Nk
  have ek : kx s = rk g m0 10 := by
    unfold kx
    rw [I.xo 13#5 (by decide), I.xo 14#5 (by decide)]
    exact E.r1314
  have hk : g.N - r = k := by omega
  refine
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp, x0 := ?_, x2 := ?_,
      xo := ?_, x12 := hx12, h := ?_, ct := ?_, aes := ?_, v8 := ?_, acc := ?_, kN := kN,
      Nk := Nk, m1 := by omega, km := by omega, mem := by rw [hmem, hk]; exact I.mem }
  · rw [hx0, I.x0, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat,
      show 16 * k + 16 = 16 * (g.N - r + 1) by omega]
  · rw [hx2, I.x2, hk]
  · intro q hq h5
    have hq' : q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] := by
      intro hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact hq (by decide)
      · exact h5 rfl
      · exact hq (by decide)
      · exact hq (by decide)
      · exact hq (by decide)
    rw [hxk q hq']; exact I.xo q hq
  · have H := I.venv.h
    have ev : ∀ i : Nat, 12 ≤ i → i ≤ 17 → u.vregs.regs (BitVec.ofNat 5 i) =
        s.vregs.regs (BitVec.ofNat 5 i) := fun i h1 h2 =>
      hH _ (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
    exact ⟨(ev 12 (by decide) (by decide)).trans H.h1, (ev 13 (by decide) (by decide)).trans H.h2,
      (ev 14 (by decide) (by decide)).trans H.h3, (ev 15 (by decide) (by decide)).trans H.h4,
      (ev 16 (by decide) (by decide)).trans H.m12, (ev 17 (by decide) (by decide)).trans H.m34⟩
  · have a0 := I.aes 0 (by decide)
    rw [hv5, ek, a0, I.x0, hk]
    have := out_block_pf L E I.mem k (le_refl _) kN (rk g m0) (fun _ _ => rfl)
    simpa using this
  · intro i h1 h2
    rw [haes i h1 h2, I.aes i (by omega), hk]
  · rw [hv8, I.v11, if_pos hk]
  · intro h4
    obtain ⟨a9, a10, a11⟩ := hacc h4
    rw [hk, hl_self]
    exact ⟨a9, a10, a11⟩

end

end AesGcmPlain.E128
end

theorem solution : type_of% @AesGcmPlain.E128.tc_start_pf_oai := @AesGcmPlain.E128.tc_start_pf_oai

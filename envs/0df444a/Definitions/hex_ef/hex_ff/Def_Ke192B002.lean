-- Prove2me | Definitions.hex_ef.hex_ff.Def_Ke192B002
-- name    : Ke192B002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:53.079638+00:00
-- url     : https://prove2.me/theorems/efff45b6-05c6-5bde-ade9-354dce1d74a1
-- title:
--   Definitions bundle Ke192B002
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 17 declarations of that development: 13 definitions, 1 inductive type or structure, 1 instance and 2 theorems. The definitions and types are `AesGcmKenc192.HeadSeg.sym`, `AesGcmKenc192.Stage6Seg.sym`, `AesGcmKenc192.Stage7Seg.sym`, `AesGcmKenc192.T.A.den`, `AesGcmKenc192.T.Agree`, `AesGcmKenc192.T.E.den`, `AesGcmKenc192.T.flagsDen`, `AesGcmKenc192.TStartSeg.sym`, `AesGcmKenc192.chain`, `AesGcmKenc192.finRed`, `AesGcmKenc192.fmem2`, `AesGcmKenc192.hcN`, `AesGcmKenc192.hcb`, `AesGcmKenc192.writeBlocks`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Kenc192_BodyMath`, `Kenc192_FrontMath`, `Kenc192_HeadRegs`, `Kenc192_Run`, `Kenc192_Stage6Regs`, `Kenc192_Stage7Regs`, `Kenc192_Sym`, `Kenc192_Sym2`, `Kenc192_TStartRegs`, `Kenc192_TlFinM`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`; the bundles `Ke192B000` and `Ke192B001` of this split.
--
--   **Imported by** (directly, in this split): the statements `AesGcmKenc192.chainBodyT_e192`, `AesGcmKenc192.chainTailT_e192`, `AesGcmKenc192.fin_tag_e192`, `AesGcmKenc192.fr_memAt_write_e192`, `AesGcmKenc192.head_aes_e192`, `AesGcmKenc192.head_misc_e192` and `AesGcmKenc192.sim_chain_e192`; the proofs of `AesGcmKenc192.chainBodyT_e192`, `AesGcmKenc192.chainTailT_e192`, `AesGcmKenc192.fin_tag_e192`, `AesGcmKenc192.fr_memAt_write_e192`, `AesGcmKenc192.from_cc2_e192`, `AesGcmKenc192.from_cc4_e192`, `AesGcmKenc192.from_cc7_e192`, `AesGcmKenc192.front_run_e192`, `AesGcmKenc192.head_aes_e192`, `AesGcmKenc192.head_misc_e192`, `AesGcmKenc192.head_regs_e192`, `AesGcmKenc192.head_x_e192`, `AesGcmKenc192.loop_run_e192`, `AesGcmKenc192.main_nonempty_e192`, `AesGcmKenc192.reachHead_e192`, `AesGcmKenc192.run_mid_e192`, `AesGcmKenc192.run_s7_e192`, `AesGcmKenc192.sim_chain_e192` and `AesGcmKenc192.tail_run_fix_e192`.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_a7.hex_b7.Def_Ke192B000
import Definitions.hex_fb.hex_ba.Def_Ke192B001

section
-- module Solutions.AesGcmKencC192.Kenc192_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 AesGcmFw

deriving instance DecidableEq for E, M

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_BodyMath
/-! # The main loop body of the 192-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-! ## GHASH -/

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKenc192.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKenc192

namespace T

open Arm64 AesGcmFw

def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .sp => s.sp
  | .lit v => v
  | .add a off => a.den s + off
  | .addr a b => a.den s + b.den s
  | .sub a b => a.den s - b.den s
  | .and a b => a.den s &&& b.den s
  | .lsr a k => a.den s >>> k
  | .lsrv a b => a.den s >>> ((b.den s).toNat % 64)
  | .csel c x y a b => csel64 c (x.den s) (y.den s) (a.den s) (b.den s)

mutual
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .zero => 0#128
  | .aese k x => AesGcmKenc192.aese (k.den s) (x.den s)
  | .mc y => AesGcmKenc192.mc (y.den s)
  | .pmull a b => AesGcmKenc192.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmKenc192.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmKenc192.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmKenc192.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmKenc192.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmKenc192.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmFw.rev64 (a.den s)
  | .rev32 a => AesGcmKenc192.rev32s (a.den s)
  | .ext8 a b => AesGcmKenc192.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmKenc192.trn p (a.den s) (b.den s)
  | .insX i x d => setLane (d.den s) i (((x.den s).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))
  | .insE i j n d => setLane (d.den s) i (getSimdLane (n.den s) 64 j)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
end

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f
  sp : s.sp = s0.sp

end T
end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x3a0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.HeadSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iHead T.init).getD T.init

end AesGcmKenc192.HeadSeg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through eleven AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 12 in `v26`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## Small facts -/

/-! ## `Head` -/

/-- The raw counter after `n` increments, from the `ivec` register of the entry state. -/
def hcN (s : State) : Nat → BitVec 128
  | 0 => rev32s (s.mem.read128 (s.regs.regs 16#5))
  | n + 1 => add4s (hcN s n) fr_hone

/-- Counter block `n` of `Head` (`n ≥ 1`; block 0 is the `ivec` register itself). -/
def hcb (s : State) (n : Nat) : BitVec 128 := rev32s (hcN s n)

/-! ## `Load` -/

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0xf80 to 0xfc0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage6Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage6 T.init).getD T.init

end AesGcmKenc192.Stage6Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0xfc0 to 0x1008) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage7Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

end AesGcmKenc192.Stage7Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xd6c to 0xda0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.TStartSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iTStart T.init).getD T.init

end AesGcmKenc192.TStartSeg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197
open AesGcmKenc192.T

/-- Memory after the counter store. -/
def fmem2 (s : State) : Memory :=
  Memory.write128 (fmem1 s) ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))

/-- The last block (`b`, tag feed `t0`) hashed with `H` (`T` the table entry, `k12` the
Karatsuba key), added to the sums `L`, `M`, `H`, reduced with `cc`, as stored to `Xi`. -/
def finRed (b t0 L M H T k12 cc : BitVec 128) : BitVec 128 :=
  let x := AesGcmFw.rev64 b ^^^ t0
  let L' := L ^^^ pmull2 x (ext8 T T)
  let M' := M ^^^ pmull (xor8 (setLane t0 0 (getSimdLane x 64 1)) x) k12
  let H' := H ^^^ pmull x (ext8 T T)
  let MM := (((M' ^^^ L') ^^^ H') ^^^ pmull L' cc) ^^^ ext8 L' L'
  AesGcmFw.rev64 (ext8 ((H' ^^^ pmull MM cc) ^^^ ext8 MM MM) ((H' ^^^ pmull MM cc) ^^^ ext8 MM MM))

end AesGcmKenc192
end



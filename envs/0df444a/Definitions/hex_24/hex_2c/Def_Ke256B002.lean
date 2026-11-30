-- Prove2me | Definitions.hex_24.hex_2c.Def_Ke256B002
-- name    : Ke256B002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:34.383761+00:00
-- url     : https://prove2.me/theorems/242c0e01-6a5f-5ca7-bd85-4cd0db89c8f7
-- title:
--   Definitions bundle Ke256B002
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 35 declarations of that development: 31 definitions, 1 inductive type or structure, 1 instance and 2 theorems. The definitions and types are `AesGcmKenc256.HeadSeg.sym`, `AesGcmKenc256.Stage7Seg.sym`, `AesGcmKenc256.T.A.den`, `AesGcmKenc256.T.Agree`, `AesGcmKenc256.T.E.den`, `AesGcmKenc256.T.flagsDen`, `AesGcmKenc256.TStartSeg.sym`, `AesGcmKenc256.TailSeg.sym`, `AesGcmKenc256.aes14`, `AesGcmKenc256.cb`, `AesGcmKenc256.chain`, `AesGcmKenc256.ct`, `AesGcmKenc256.ctr`, `AesGcmKenc256.ctrN`, `AesGcmKenc256.finRed`, `AesGcmKenc256.fmem1`, `AesGcmKenc256.fmem2`, `AesGcmKenc256.hcN`, `AesGcmKenc256.hcb`, `AesGcmKenc256.kH`, `AesGcmKenc256.kL`, `AesGcmKenc256.kM`, `AesGcmKenc256.lct`, `AesGcmKenc256.mids`, `AesGcmKenc256.pows`, `AesGcmKenc256.proR`, `AesGcmKenc256.red8`, `AesGcmKenc256.redc`, `AesGcmKenc256.rnd`, `AesGcmKenc256.writeBlocks`, `AesGcmKenc256.wst`, `AesGcmKenc256.x0`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Kenc256_BodyMath`, `Kenc256_FrontMath`, `Kenc256_HeadRegs`, `Kenc256_Ops`, `Kenc256_Pro`, `Kenc256_Run`, `Kenc256_Stage7Regs`, `Kenc256_Sym`, `Kenc256_Sym2`, `Kenc256_TStartRegs`, `Kenc256_TailRegs`, `Kenc256_TlFinM`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`; the bundles `Ke256B000` and `Ke256B001` of this split.
--
--   **Imported by** (directly, in this split): the statements `AesGcmKenc256.aes14_gctr_e256`, `AesGcmKenc256.chainBodyT_e256`, `AesGcmKenc256.chainHead_e256`, `AesGcmKenc256.chainTailT_e256`, `AesGcmKenc256.fin_tag_e256`, `AesGcmKenc256.fr_memAt_write_e256`, `AesGcmKenc256.head_aes_e256`, `AesGcmKenc256.head_misc_e256`, `AesGcmKenc256.load_ct_e256`, `AesGcmKenc256.load_ctr_e256`, `AesGcmKenc256.load_mem_e256`, `AesGcmKenc256.seg_ghash_e256`, `AesGcmKenc256.sim_chain_e256` and `AesGcmKenc256.tail_ghash_e256`; the proofs of `AesGcmKenc256.aes14_gctr_e256`, `AesGcmKenc256.after_loop_e256`, `AesGcmKenc256.chainBodyT_e256`, `AesGcmKenc256.chainHead_e256`, `AesGcmKenc256.chainTailT_e256`, `AesGcmKenc256.fin_tag_e256`, `AesGcmKenc256.fr_memAt_write_e256`, `AesGcmKenc256.from_cc1_e256`, `AesGcmKenc256.from_cc3_e256`, `AesGcmKenc256.from_cc5_e256`, `AesGcmKenc256.from_cc7_e256`, `AesGcmKenc256.head_aes_e256`, `AesGcmKenc256.head_misc_e256`, `AesGcmKenc256.head_regs_e256`, `AesGcmKenc256.head_x_e256`, `AesGcmKenc256.load_ct_e256`, `AesGcmKenc256.load_ctr_e256`, `AesGcmKenc256.load_mem_e256`, `AesGcmKenc256.load_ptrs_e256`, `AesGcmKenc256.load_x_e256`, `AesGcmKenc256.loop_run_e256`, `AesGcmKenc256.main_nonempty_e256`, `AesGcmKenc256.reachHead_e256`, `AesGcmKenc256.run_mid_e256`, `AesGcmKenc256.run_s7_e256`, `AesGcmKenc256.seg_ghash_e256`, `AesGcmKenc256.sim_chain_e256`, `AesGcmKenc256.tail_ghash_e256` and `AesGcmKenc256.tail_run_fix_e256`.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Definitions.hex_55.hex_2d.Def_Ke256B001

section
-- module Solutions.AesGcmKencC256.Kenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc256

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

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 AesGcmFw

/-- One full round: `AESE` then `AESMC`. -/
def rnd (k x : BitVec 128) : BitVec 128 := mc (aese k x)

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 AesGcmFw

deriving instance DecidableEq for E, M

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_BodyMath
/-! # The main loop body of the 256-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- The state after `j` full rounds. -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => rnd (K j) (wst K p j)
/-- AES-256 as the kernel computes it. -/
def aes14 (K : Nat → BitVec 128) (p : BitVec 128) : BitVec 128 := aese (K 13) (wst K p 13) ^^^ K 14
/-- `v30` advanced `n` times by `v31`. -/
def ctrN (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 30#5
  | n + 1 => add4s (ctrN s n) (s.vregs.regs 31#5)
/-- The counter block built from `ctrN s n`. -/
def ctr (s : State) (n : Nat) : BitVec 128 := rev32s (ctrN s n)
/-- The counter block used for block `i` of this iteration. -/
def cb (s : State) (i : Nat) : BitVec 128 :=
  if i < 5 then s.vregs.regs (BitVec.ofNat 5 i) else ctr s (i - 5)
/-- Output block `i`. -/
def ct (s : State) (i : Nat) : BitVec 128 := pt s i ^^^ aes14 (rk s) (cb s i)

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-! ## GHASH -/

/-- The reduction (`AesGcmKdec.red8` for `k = 0xc2 << 56`). -/
def red8 (k : BitVec 64) (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) k ^^^ swap64 L
  H ^^^ pm (lo b) k ^^^ swap64 b

def pows (s : State) : List (BitVec 128 × BitVec 128) :=
  powOff.zipIdx.map fun p => (blk' s p.2, tab s p.1)
def mids (s : State) : List (BitVec 128 × BitVec 64) :=
  [(blk' s 0, hi (tab s 192)), (blk' s 1, lo (tab s 192)), (blk' s 2, hi (tab s 144)),
   (blk' s 3, lo (tab s 144)), (blk' s 4, hi (tab s 96)), (blk' s 5, lo (tab s 96)),
   (blk' s 6, hi (tab s 48)), (blk' s 7, lo (tab s 48))]
/-- The reduction constant loaded from `x10`. -/
def redc (s : State) : BitVec 64 := lo (s.mem.readSimdSized .D64 (s.regs.regs 10#5))

/-- The first block as the kernel holds it. -/
def x0 (s : State) : BitVec 128 :=
  AesGcmFw.rev64 (s.vregs.regs 8#5) ^^^ ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)
def kL (s : State) : BitVec 128 :=
  pmull2 (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kH (s : State) : BitVec 128 :=
  pmull (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kM (s : State) : BitVec 128 :=
  pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) (tab s 48) ^^^
    pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) (tab s 48)

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKenc256.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKenc256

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
  | .aese k x => AesGcmKenc256.aese (k.den s) (x.den s)
  | .mc y => AesGcmKenc256.mc (y.den s)
  | .pmull a b => AesGcmKenc256.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmKenc256.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmKenc256.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmKenc256.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmKenc256.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmKenc256.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmFw.rev64 (a.den s)
  | .rev32 a => AesGcmKenc256.rev32s (a.den s)
  | .ext8 a b => AesGcmKenc256.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmKenc256.trn p (a.den s) (b.den s)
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
end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x424) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256.HeadSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc256 AesGcmKenc256.T

def sym : T.SSt := (T.run iHead T.init).getD T.init

end AesGcmKenc256.HeadSeg
end

section
-- module Solutions.AesGcmKencC256.Kenc256_TailRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Tail`
(function offsets 0xa08 to 0xef8) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256.TailSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc256

def sym : SSt := (run iTail init).getD init

end AesGcmKenc256.TailSeg
end

section
-- module Solutions.AesGcmKencC256.Kenc256_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through thirteen AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 14 in `v28`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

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

/-- Output block `i` of `Load`: input XOR `v_i` XOR `v28` (`EOR3`). -/
def lct (s : State) (i : Nat) : BitVec 128 :=
  pt s i ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 28#5

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Pro
/-! # The prologue `+0x8 … +0x2c`: one lemma per instruction over an opaque state

Port of the constant-time batch's `chainPro` (`AesGcmDebianCtKenc/Top.lean`), tracking the memory
(`proMem`) and the vector registers instead of permissions only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- The registers after the prologue. -/
def proR (r : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd r 9#5 (r 1#5 >>> 3)) 16#5 (r 4#5)) 8#5 (r 5#5)) 5#5 0xc200000000000000#64

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0x114c to 0x1194) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256.Stage7Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc256 AesGcmKenc256.T

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

end AesGcmKenc256.Stage7Seg
end

section
-- module Solutions.AesGcmKencC256.Kenc256_TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xef8 to 0xf2c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256.TStartSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc256 AesGcmKenc256.T

def sym : T.SSt := (T.run iTStart T.init).getD T.init

end AesGcmKenc256.TStartSeg
end

section
-- module Solutions.AesGcmKencC256.Kenc256_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197
open AesGcmKenc256.T

/-- Memory after the counter store. -/
def fmem1 (s : State) : Memory :=
  Memory.write128 s.mem ((s.regs.regs 16#5) + 0x0000000000000000#64) (rev32s (s.vregs.regs 30#5))
/-- Memory after the last output block. -/
def fmem2 (s : State) : Memory :=
  Memory.write128 (fmem1 s) (s.regs.regs 2#5)
    (vbif ((s.vregs.regs 9#5) &&& fmask s) (Memory.read128 s.mem (s.regs.regs 2#5)) (fmask s))

/-- The last block (`b`, tag feed `t0`) hashed with `H` (`T` the table entry, `k12` the
Karatsuba key), added to the sums `L`, `M`, `H`, reduced with `cc`, as stored to `Xi`. -/
def finRed (b t0 L M H T k12 cc : BitVec 128) : BitVec 128 :=
  let x := AesGcmFw.rev64 b ^^^ t0
  let L' := L ^^^ pmull2 x (ext8 T T)
  let M' := M ^^^ pmull (xor8 (setLane t0 0 (getSimdLane x 64 1)) x) k12
  let H' := H ^^^ pmull x (ext8 T T)
  let MM := (((M' ^^^ L') ^^^ H') ^^^ pmull L' cc) ^^^ ext8 L' L'
  AesGcmFw.rev64 (ext8 ((H' ^^^ pmull MM cc) ^^^ ext8 MM MM) ((H' ^^^ pmull MM cc) ^^^ ext8 MM MM))

end AesGcmKenc256
end



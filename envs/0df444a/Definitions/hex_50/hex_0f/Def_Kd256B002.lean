-- Prove2me | Definitions.hex_50.hex_0f.Def_Kd256B002
-- name    : Kd256B002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T02:47:25.376166+00:00
-- url     : https://prove2.me/theorems/500f5a32-d5ea-5078-8e7b-583da633ccda
-- title:
--   Definitions bundle Kd256B002
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 51 declarations of that development: 44 definitions, 3 inductive types or structures, 2 instances and 2 theorems. The definitions and types are `AesGcmAllKenc256.HeadSeg.sym`, `AesGcmAllKenc256.One`, `AesGcmAllKenc256.Perm0`, `AesGcmAllKenc256.Rel`, `AesGcmAllKenc256.SI`, `AesGcmAllKenc256.Sim`, `AesGcmAllKenc256.Stage1Seg.sym`, `AesGcmAllKenc256.Stage2Seg.sym`, `AesGcmAllKenc256.Stage3Seg.sym`, `AesGcmAllKenc256.Stage4Seg.sym`, `AesGcmAllKenc256.Stage5Seg.sym`, `AesGcmAllKenc256.Stage6Seg.sym`, `AesGcmAllKenc256.Stage7Seg.sym`, `AesGcmAllKenc256.T.A.den`, `AesGcmAllKenc256.T.Agree`, `AesGcmAllKenc256.T.E.den`, `AesGcmAllKenc256.T.flagsDen`, `AesGcmAllKenc256.TStartSeg.sym`, `AesGcmAllKenc256.cb`, `AesGcmAllKenc256.chain`, `AesGcmAllKenc256.ct`, `AesGcmAllKenc256.ctr`, `AesGcmAllKenc256.ctrN`, `AesGcmAllKenc256.finRed`, `AesGcmAllKenc256.fmem1`, `AesGcmAllKenc256.fmem2`, `AesGcmAllKenc256.hcN`, `AesGcmAllKenc256.hcb`, `AesGcmAllKenc256.kH`, `AesGcmAllKenc256.kL`, `AesGcmAllKenc256.kM`, `AesGcmAllKenc256.mids`, `AesGcmAllKenc256.pows`, `AesGcmAllKenc256.proR`, `AesGcmAllKenc256.red8`, `AesGcmAllKenc256.redc`, `AesGcmAllKenc256.sH`, `AesGcmAllKenc256.sM`, `AesGcmAllKenc256.tb`, `AesGcmAllKenc256.writeBlocks` and 7 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `AllGhash_Math`, `AllKenc256_BodyMath`, `AllKenc256_FrontMath`, `AllKenc256_HeadRegs`, `AllKenc256_Pro`, `AllKenc256_Run`, `AllKenc256_Stage1Regs`, `AllKenc256_Stage2Regs`, `AllKenc256_Stage3Regs`, `AllKenc256_Stage4Regs`, `AllKenc256_Stage5Regs`, `AllKenc256_Stage6Regs`, `AllKenc256_Stage7Regs`, `AllKenc256_Sym`, `AllKenc256_Sym2`, `AllKenc256_TStartRegs`, `AllKenc256_TlFinM`, `AllKenc256_TlInv`, `AllKenc256_TlMath`, `AllKenc_KdecAgg`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebianAll_Spec`, `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`; the bundles `Kd256B000` and `Kd256B001` of this split.
--
--   **Imported by** (directly, in this split): the statements `AesGcmAllKenc256.RdT.perm_e256`, `AesGcmAllKenc256.Rd.perm_e256`, `AesGcmAllKenc256.Sim.cons_e256`, `AesGcmAllKenc256.Sim.nil_e256`, `AesGcmAllKenc256.Wr.perm_e256`, `AesGcmAllKenc256.body_ghash_e256`, `AesGcmAllKenc256.chainBodyT_e256`, `AesGcmAllKenc256.chainHead_e256`, `AesGcmAllKenc256.chainTailT_e256`, `AesGcmAllKenc256.fin_mem_e256`, `AesGcmAllKenc256.fin_tag_e256`, `AesGcmAllKenc256.ghash_step_e256`, `AesGcmAllKenc256.head_aes_e256`, `AesGcmAllKenc256.head_misc_e256`, `AesGcmAllKenc256.load_ctr_e256`, `AesGcmAllKenc256.load_mem_e256`, `AesGcmAllKenc256.one_ldp_off_e256`, `AesGcmAllKenc256.one_ldp_post_e256`, `AesGcmAllKenc256.one_ldr_off_e256`, `AesGcmAllKenc256.one_ldrd_off_e256`, `AesGcmAllKenc256.one_pure_e256`, `AesGcmAllKenc256.one_stp_post_e256`, `AesGcmAllKenc256.rel_self_e256`, `AesGcmAllKenc256.run_s1_e256`, `AesGcmAllKenc256.run_s3_e256`, `AesGcmAllKenc256.run_s5_e256`, `AesGcmAllKenc256.run_s7_e256`, `AesGcmAllKenc256.seg_ghash_e256`, `AesGcmAllKenc256.sim_chain_e256` and `AesGcmAllKenc256.tail_ghash_e256`; the proofs of `AesGcmAllKenc256.FinSeg.out_x0_e256`, `AesGcmAllKenc256.Fin_x_e256`, `AesGcmAllKenc256.RdT.perm_e256`, `AesGcmAllKenc256.Rd.perm_e256`, `AesGcmAllKenc256.Sim.cons_e256`, `AesGcmAllKenc256.Sim.nil_e256`, `AesGcmAllKenc256.Stage1Seg.out_mem_e256`, `AesGcmAllKenc256.Stage1Seg.out_v16_e256`, `AesGcmAllKenc256.Stage1Seg.out_v17_e256`, `AesGcmAllKenc256.Stage1Seg.out_v18_e256`, `AesGcmAllKenc256.Stage1Seg.out_v19_e256`, `AesGcmAllKenc256.Stage1Seg.out_v20_e256`, `AesGcmAllKenc256.Stage1Seg.out_v21_e256`, `AesGcmAllKenc256.Stage1Seg.out_v22_e256`, `AesGcmAllKenc256.Stage1Seg.out_v23_e256`, `AesGcmAllKenc256.Stage1Seg.out_v24_e256`, `AesGcmAllKenc256.Stage1Seg.out_v25_e256`, `AesGcmAllKenc256.Stage1Seg.out_v29_e256`, `AesGcmAllKenc256.Stage1Seg.out_v2_e256`, `AesGcmAllKenc256.Stage1Seg.out_v30_e256`, `AesGcmAllKenc256.Stage1Seg.out_v3_e256`, `AesGcmAllKenc256.Stage1Seg.out_v4_e256`, `AesGcmAllKenc256.Stage1Seg.out_v5_e256`, `AesGcmAllKenc256.Stage1Seg.out_v6_e256`, `AesGcmAllKenc256.Stage1Seg.out_v7_e256`, `AesGcmAllKenc256.Stage1Seg.out_v9_e256`, `AesGcmAllKenc256.Stage1Seg.out_x0_e256`, `AesGcmAllKenc256.Stage1Seg.out_x2_e256`, `AesGcmAllKenc256.Stage1_x_e256`, `AesGcmAllKenc256.Stage2Seg.out_mem_e256`, `AesGcmAllKenc256.Stage2Seg.out_v16_e256`, `AesGcmAllKenc256.Stage2Seg.out_v17_e256`, `AesGcmAllKenc256.Stage2Seg.out_v18_e256`, `AesGcmAllKenc256.Stage2Seg.out_v19_e256`, `AesGcmAllKenc256.Stage2Seg.out_v20_e256`, `AesGcmAllKenc256.Stage2Seg.out_v21_e256`, `AesGcmAllKenc256.Stage2Seg.out_v22_e256`, `AesGcmAllKenc256.Stage2Seg.out_v23_e256`, `AesGcmAllKenc256.Stage2Seg.out_v24_e256`, `AesGcmAllKenc256.Stage2Seg.out_v25_e256`, `AesGcmAllKenc256.Stage2Seg.out_v29_e256`, `AesGcmAllKenc256.Stage2Seg.out_v30_e256`, `AesGcmAllKenc256.Stage2Seg.out_v3_e256`, `AesGcmAllKenc256.Stage2Seg.out_v4_e256`, `AesGcmAllKenc256.Stage2Seg.out_v5_e256`, `AesGcmAllKenc256.Stage2Seg.out_v6_e256`, `AesGcmAllKenc256.Stage2Seg.out_v7_e256`, `AesGcmAllKenc256.Stage2Seg.out_v9_e256`, `AesGcmAllKenc256.Stage2Seg.out_x0_e256`, `AesGcmAllKenc256.Stage2Seg.out_x2_e256`, `AesGcmAllKenc256.Stage2_x_e256`, `AesGcmAllKenc256.Stage3Seg.out_mem_e256`, `AesGcmAllKenc256.Stage3Seg.out_v16_e256`, `AesGcmAllKenc256.Stage3Seg.out_v17_e256`, `AesGcmAllKenc256.Stage3Seg.out_v18_e256`, `AesGcmAllKenc256.Stage3Seg.out_v19_e256`, `AesGcmAllKenc256.Stage3Seg.out_v20_e256`, `AesGcmAllKenc256.Stage3Seg.out_v21_e256`, `AesGcmAllKenc256.Stage3Seg.out_v22_e256`, `AesGcmAllKenc256.Stage3Seg.out_v23_e256`, `AesGcmAllKenc256.Stage3Seg.out_v24_e256`, `AesGcmAllKenc256.Stage3Seg.out_v25_e256`, `AesGcmAllKenc256.Stage3Seg.out_v29_e256`, `AesGcmAllKenc256.Stage3Seg.out_v30_e256`, `AesGcmAllKenc256.Stage3Seg.out_v4_e256`, `AesGcmAllKenc256.Stage3Seg.out_v5_e256`, `AesGcmAllKenc256.Stage3Seg.out_v6_e256`, `AesGcmAllKenc256.Stage3Seg.out_v7_e256`, `AesGcmAllKenc256.Stage3Seg.out_v9_e256`, `AesGcmAllKenc256.Stage3Seg.out_x0_e256`, `AesGcmAllKenc256.Stage3Seg.out_x2_e256`, `AesGcmAllKenc256.Stage3_x_e256`, `AesGcmAllKenc256.Stage4Seg.out_mem_e256`, `AesGcmAllKenc256.Stage4Seg.out_v16_e256`, `AesGcmAllKenc256.Stage4Seg.out_v17_e256`, `AesGcmAllKenc256.Stage4Seg.out_v18_e256`, `AesGcmAllKenc256.Stage4Seg.out_v19_e256`, `AesGcmAllKenc256.Stage4Seg.out_v29_e256`, `AesGcmAllKenc256.Stage4Seg.out_v30_e256`, `AesGcmAllKenc256.Stage4Seg.out_v5_e256`, `AesGcmAllKenc256.Stage4Seg.out_v6_e256`, `AesGcmAllKenc256.Stage4Seg.out_v7_e256`, `AesGcmAllKenc256.Stage4Seg.out_v9_e256`, `AesGcmAllKenc256.Stage4Seg.out_x0_e256`, `AesGcmAllKenc256.Stage4Seg.out_x2_e256`, `AesGcmAllKenc256.Stage4_x_e256`, `AesGcmAllKenc256.Stage5Seg.out_mem_e256`, `AesGcmAllKenc256.Stage5Seg.out_v16_e256`, `AesGcmAllKenc256.Stage5Seg.out_v17_e256`, `AesGcmAllKenc256.Stage5Seg.out_v18_e256`, `AesGcmAllKenc256.Stage5Seg.out_v19_e256`, `AesGcmAllKenc256.Stage5Seg.out_v24_e256`, `AesGcmAllKenc256.Stage5Seg.out_v29_e256`, `AesGcmAllKenc256.Stage5Seg.out_v30_e256`, `AesGcmAllKenc256.Stage5Seg.out_v6_e256`, `AesGcmAllKenc256.Stage5Seg.out_v7_e256`, `AesGcmAllKenc256.Stage5Seg.out_v9_e256`, `AesGcmAllKenc256.Stage5Seg.out_x0_e256`, `AesGcmAllKenc256.Stage5Seg.out_x2_e256`, `AesGcmAllKenc256.Stage5_x_e256`, `AesGcmAllKenc256.Stage6Seg.out_mem_e256`, `AesGcmAllKenc256.Stage6Seg.out_v16_e256`, `AesGcmAllKenc256.Stage6Seg.out_v17_e256`, `AesGcmAllKenc256.Stage6Seg.out_v18_e256`, `AesGcmAllKenc256.Stage6Seg.out_v19_e256`, `AesGcmAllKenc256.Stage6Seg.out_v29_e256`, `AesGcmAllKenc256.Stage6Seg.out_v30_e256`, `AesGcmAllKenc256.Stage6Seg.out_v7_e256`, `AesGcmAllKenc256.Stage6Seg.out_v9_e256`, `AesGcmAllKenc256.Stage6Seg.out_x0_e256`, `AesGcmAllKenc256.Stage6Seg.out_x2_e256`, `AesGcmAllKenc256.Stage6_x_e256`, `AesGcmAllKenc256.Stage7Seg.out_mem_e256`, `AesGcmAllKenc256.Stage7Seg.out_v16_e256`, `AesGcmAllKenc256.Stage7Seg.out_v17_e256`, `AesGcmAllKenc256.Stage7Seg.out_v18_e256`, `AesGcmAllKenc256.Stage7Seg.out_v19_e256`, `AesGcmAllKenc256.Stage7Seg.out_v21_e256`, `AesGcmAllKenc256.Stage7Seg.out_v29_e256`, `AesGcmAllKenc256.Stage7Seg.out_v30_e256`, `AesGcmAllKenc256.Stage7Seg.out_v9_e256`, `AesGcmAllKenc256.Stage7Seg.out_x0_e256`, `AesGcmAllKenc256.Stage7Seg.out_x2_e256`, `AesGcmAllKenc256.Stage7_x_e256`, `AesGcmAllKenc256.Wr.perm_e256`, `AesGcmAllKenc256.body_ghash_e256`, `AesGcmAllKenc256.casc1_step_e256`, `AesGcmAllKenc256.casc3_step_e256`, `AesGcmAllKenc256.casc5_step_e256`, `AesGcmAllKenc256.casc7_step_e256`, `AesGcmAllKenc256.chainBodyT_e256`, `AesGcmAllKenc256.chainHead_e256`, `AesGcmAllKenc256.chainTailT_e256`, `AesGcmAllKenc256.epi_done_e256`, `AesGcmAllKenc256.fin_mem_e256`, `AesGcmAllKenc256.fin_tag_e256`, `AesGcmAllKenc256.from_cc1_e256`, `AesGcmAllKenc256.from_cc2_e256`, `AesGcmAllKenc256.from_cc3_e256`, `AesGcmAllKenc256.from_cc4_e256`, `AesGcmAllKenc256.from_cc5_e256`, `AesGcmAllKenc256.from_cc6_e256`, `AesGcmAllKenc256.from_cc7_e256`, `AesGcmAllKenc256.front_run_e256`, `AesGcmAllKenc256.ghash_step_e256`, `AesGcmAllKenc256.head_aes_e256`, `AesGcmAllKenc256.head_misc_e256`, `AesGcmAllKenc256.head_regs_e256`, `AesGcmAllKenc256.head_x_e256`, `AesGcmAllKenc256.load_ct_e256`, `AesGcmAllKenc256.load_ctr_e256`, `AesGcmAllKenc256.load_mem_e256`, `AesGcmAllKenc256.load_ptrs_e256`, `AesGcmAllKenc256.load_x_e256`, `AesGcmAllKenc256.loop_run_e256`, `AesGcmAllKenc256.one_ldp_off_e256`, `AesGcmAllKenc256.one_ldp_post_e256`, `AesGcmAllKenc256.one_ldr_off_e256`, `AesGcmAllKenc256.one_ldrd_off_e256`, `AesGcmAllKenc256.one_pure_e256`, `AesGcmAllKenc256.one_stp_post_e256`, `AesGcmAllKenc256.reachHead_e256`, `AesGcmAllKenc256.rel_self_e256`, `AesGcmAllKenc256.run_mid_e256`, `AesGcmAllKenc256.run_s1_e256`, `AesGcmAllKenc256.run_s3_e256`, `AesGcmAllKenc256.run_s5_e256`, `AesGcmAllKenc256.run_s7_e256`, `AesGcmAllKenc256.seg_ghash_e256`, `AesGcmAllKenc256.sim_chain_e256`, `AesGcmAllKenc256.tail_ghash_e256`, `AesGcmAllKenc256.tail_run_fix_e256` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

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

section
-- module Solutions.AesGcmKencD256.AllGhash_Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-- The 256-bit value with low product `L`, high product `H` and middle product `M`. -/
def K (L H M : BitVec 128) : BitVec 256 :=
  (hi H ++ (lo H ^^^ hi (M ^^^ L ^^^ H))) ++ ((hi L ^^^ lo (M ^^^ L ^^^ H)) ++ lo L)

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

end AesGcmGh
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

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

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

deriving instance DecidableEq for E, M

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_BodyMath
/-! # The main loop body of the 256-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmAllKencMath.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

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

/-- The reduction (`AesGcmAllKencMath.red8` for `k = 0xc2 << 56`). -/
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
  AesGcmAllFw.rev64 (s.vregs.regs 8#5) ^^^ ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)
def kL (s : State) : BitVec 128 :=
  pmull2 (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kH (s : State) : BitVec 128 :=
  pmull (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kM (s : State) : BitVec 128 :=
  pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 11#5)) (AesGcmAllFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 13#5)) (AesGcmAllFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48) ^^^
    pmull2 (trn 1 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmAllFw.rev64 (s.vregs.regs 15#5)) (AesGcmAllFw.rev64 (s.vregs.regs 14#5))) (tab s 48)

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmAllKenc256.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

namespace T

open Arm64 AesGcmAllFw

deriving instance DecidableEq for E, M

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
  | .aese k x => AesGcmAllKenc256.aese (k.den s) (x.den s)
  | .mc y => AesGcmAllKenc256.mc (y.den s)
  | .pmull a b => AesGcmAllKenc256.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmAllKenc256.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmAllKenc256.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmAllKenc256.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmAllKenc256.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmAllKenc256.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmAllFw.rev64 (a.den s)
  | .rev32 a => AesGcmAllKenc256.rev32s (a.den s)
  | .ext8 a b => AesGcmAllKenc256.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmAllKenc256.trn p (a.den s) (b.den s)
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
end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x424) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iHead T.init).getD T.init

end AesGcmAllKenc256.HeadSeg
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecAgg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmAllKencMath

open AesGcmDebian AesGcmAllFw AesGcmGh Sp80038D

/-- `EXT #8` of a register with itself: the halves swapped. -/
def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v

/-- The reduction of the kernels: two `PMULL`s by `0xc2 << 56`, two `EXT`s, `EOR3`s. -/
def red8 (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) c64 ^^^ swap64 L
  H ^^^ pm (lo b) c64 ^^^ swap64 b

/-- The accumulators over a list of blocks, each paired with the table power it is multiplied by:
the head with `H^len`, the last with `H^1`. -/
def accL (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (twist (hpow H (cs.length + 1)))) ^^^ accL H cs
def accH (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (twist (hpow H (cs.length + 1)))) ^^^ accH H cs
def accM (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) ^^^
      accM H cs

end AesGcmAllKencMath
end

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

/-! ## `Head` -/

/-- The raw counter after `n` increments, from the `ivec` register of the entry state. -/
def hcN (s : State) : Nat → BitVec 128
  | 0 => rev32s (s.mem.read128 (s.regs.regs 16#5))
  | n + 1 => add4s (hcN s n) fr_hone

/-- Counter block `n` of `Head` (`n ≥ 1`; block 0 is the `ivec` register itself). -/
def hcb (s : State) (n : Nat) : BitVec 128 := rev32s (hcN s n)

/-! ## `Load` -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Pro
/-! # The prologue `+0x8 … +0x2c`: one lemma per instruction over an opaque state

Port of the constant-time batch's `chainPro` (`AesGcmDebianCtKenc/Top.lean`), tracking the memory
(`proMem`) and the vector registers instead of permissions only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-- The registers after the prologue. -/
def proR (r : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd r 9#5 (r 1#5 >>> 3)) 16#5 (r 4#5)) 8#5 (r 5#5)) 5#5 0xc200000000000000#64

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xfe8 to 0x1018) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage1 T.init).getD T.init

end AesGcmAllKenc256.Stage1Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0x1018 to 0x1050) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage2 T.init).getD T.init

end AesGcmAllKenc256.Stage2Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0x1050 to 0x108c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage3 T.init).getD T.init

end AesGcmAllKenc256.Stage3Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0x108c to 0x10c4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage4 T.init).getD T.init

end AesGcmAllKenc256.Stage4Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0x10c4 to 0x110c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage5 T.init).getD T.init

end AesGcmAllKenc256.Stage5Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0x110c to 0x114c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage6 T.init).getD T.init

end AesGcmAllKenc256.Stage6Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Stage7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage7`
(function offsets 0x114c to 0x1194) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage7Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iStage7 T.init).getD T.init

end AesGcmAllKenc256.Stage7Seg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xef8 to 0xf2c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.TStartSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

def sym : T.SSt := (T.run iTStart T.init).getD T.init

end AesGcmAllKenc256.TStartSeg
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

def sH (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | q + 1 => sH H r c q ^^^ pm (hi (c q)) (hi (twist (hpow H (r - q))))
def sM (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | q + 1 => sM H r c q ^^^ pm (lo (c q) ^^^ hi (c q))
      (lo (twist (hpow H (r - q))) ^^^ hi (twist (hpow H (r - q))))

/-! ## Memory -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197
open AesGcmAllKenc256.T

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
  let x := AesGcmAllFw.rev64 b ^^^ t0
  let L' := L ^^^ pmull2 x (ext8 T T)
  let M' := M ^^^ pmull (xor8 (setLane t0 0 (getSimdLane x 64 1)) x) k12
  let H' := H ^^^ pmull x (ext8 T T)
  let MM := (((M' ^^^ L') ^^^ H') ^^^ pmull L' cc) ^^^ ext8 L' L'
  AesGcmAllFw.rev64 (ext8 ((H' ^^^ pmull MM cc) ^^^ ext8 MM MM) ((H' ^^^ pmull MM cc) ^^^ ext8 MM MM))

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlInv
/-! # Invariants of the tail

With `k` blocks done on entry and `r = N - k` tail blocks:
* `CC k c s` — after `TStart` and `Casc1 … Casc(c-1)` (`1 ≤ c ≤ 8`), so `r ≤ 9 - c`: the first tail
  block is computed (`v9`), the counter registers are shifted down by `c - 1`, `v30` counts back.
* `SI k q i s` — at the entry of `Stage i` (`i ≤ 7`) or of `Fin` (`i = 8`), `q = i + r - 9` tail
  blocks stored and hashed into the Karatsuba sums `v17`/`v18`/`v19`, block `k + q` pending in `v9`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-- The tail blocks after `k` as GHASH inputs, the first absorbing the tag. -/
def tb (g : LG) (k : Nat) : Nat → BitVec 128 :=
  tblk (g.acc k) (fun i => blockOfBytes (yb g (k + i)))

/-- At the entry of `Stage i` / `Fin`, `q` tail blocks done. -/
structure SI (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k q i : Nat) (s : State) : Prop where
  B : TB pl ex g m0 s
  pc : s.pc = pl.base + BitVec.ofNat 64 (stPc i)
  hq : q + 9 = i + (g.N - k)
  hi : 1 ≤ i ∧ i ≤ 8
  hk : k < g.N
  hr : g.N ≤ k + 8
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + q + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (k + q))
  v9 : leBytes 16 (s.vregs.regs 9#5) = yb g (k + q)
  v16 : s.vregs.regs 16#5 = if q = 0 then ext8 (g.acc k) (g.acc k) else 0
  acc : 2 ≤ i → s.vregs.regs 17#5 = sL g.H (g.N - k) (tb g k) q ∧
    s.vregs.regs 18#5 = sM g.H (g.N - k) (tb g k) q ∧
    s.vregs.regs 19#5 = sH g.H (g.N - k) (tb g k) q
  ks : ∀ j, i ≤ j → j ≤ 7 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + q + 1 + (j - i))
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 g.N
  hA : i ≤ 4 → HA g m0 s
  hB : i = 6 → s.vregs.regs 24#5 = Tm g m0 96
  hC : i = 8 → s.vregs.regs 21#5 = Tm g m0 48
  mem : MemAt g m0 s.mem (k + q)

end AesGcmAllKenc256
end



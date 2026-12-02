-- Prove2me | Definitions.hex_78.hex_c0.Def_BsD000
-- name    : BsD000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:10.854067+00:00
-- url     : https://prove2.me/theorems/78c03984-574d-5f6d-9ce2-11da79fcd5d1
-- title:
--   Definitions bundle BsD000
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 194 declarations of that development: 158 definitions, 12 inductive types or structures, 1 instance and 23 theorems. The definitions and types are `AesGcmAll128.B.Bnd`, `AesGcmAllFw.CpuHas`, `AesGcmAllFw.Done`, `AesGcmAllFw.Gate`, `AesGcmAllFw.KeptRegs`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.Readable`, `AesGcmAllFw.Ret`, `AesGcmAllFw.Slice`, `AesGcmAllFw.T`, `AesGcmAllFw.mkS`, `AesGcmAllFw.splice`, `AesGcmAllFw.upd`, `AesGcmAllInitFrozen.KeepRx`, `AesGcmAllInitFrozen.Wr`, `AesGcmDebianAll.Bs.CF`, `AesGcmDebianAll.Bs.CI`, `AesGcmDebianAll.Bs.E8.A`, `AesGcmDebianAll.Bs.E8.F`, `AesGcmDebianAll.Bs.E8.Rd`, `AesGcmDebianAll.Bs.E8.W`, `AesGcmDebianAll.Bs.E8.W0`, `AesGcmDebianAll.Bs.E8.chk`, `AesGcmDebianAll.Bs.E8.fbits`, `AesGcmDebianAll.Bs.E8.gateB`, `AesGcmDebianAll.Bs.E8.ldLt`, `AesGcmDebianAll.Bs.E8.lift`, `AesGcmDebianAll.Bs.E8.noMidr`, `AesGcmDebianAll.Bs.E8.tr`, `AesGcmDebianAll.Bs.E8.words`, `AesGcmDebianAll.Bs.EA`, `AesGcmDebianAll.Bs.EK`, `AesGcmDebianAll.Bs.EL`, `AesGcmDebianAll.Bs.EM`, `AesGcmDebianAll.Bs.KC.A`, `AesGcmDebianAll.Bs.KC.F`, `AesGcmDebianAll.Bs.KC.MI`, `AesGcmDebianAll.Bs.KC.VI`, `AesGcmDebianAll.Bs.KC.Wr` and 130 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Bsaes.Defs`, `Bsaes.E8Code`, `Bsaes.E8Loop`, `Bsaes.E8Ops`, `Bsaes.E8Seg`, `Bsaes.KCCode`, `Bsaes.KCLoop`, `Bsaes.KCMem`, `Bsaes.MainBP`, `Bsaes.MainCode`, `Bsaes.MainDefs`, `Bsaes.MainE2`, `Bsaes.MainE3`, `Bsaes.MainE6`, `Bsaes.MainMath`, `Bsaes.MainMem`, `Bsaes.MainS3`, `Bsaes.MainT1`, `Bsaes.MathA`, `Bsaes.MathBits`, `Bsaes.MathDefs`, `Bsaes.MathE`, `Bsaes.MathK`, `Bsaes.MathL`, `Bsaes.MathLin`, `Bsaes.MathM`, `Bsaes.MathS`, `CaesMath.KeyMath`, `Fw.Call`, `Fw.Exec`, `Fw.Mem`, `Fw.MkS`, `Fw.Pieces`, `Fw.Program`, `Gcm128.B_Within`, `ProvInit.Frozen`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebianAll_Spec`, `Def_AesGcmDebian_Ref`, `Def_AesGcmDebian_Spec`, `Def_Arm64V2_Isa`, `Def_Arm64_ISA_Semantics` and `Def_UserSpace_Addr`.
--
--   **Imported by** (directly, in this split): the bundle `BsD002`; the statements `AesGcmDebianAll.Bs.KC.body_bs`, `AesGcmDebianAll.Bs.Main.big_loop_bs`, `AesGcmDebianAll.Bs.Main.big_ok_bs`, `AesGcmDebianAll.Bs.checkA_ok_bs`, `AesGcmDebianAll.Bs.e8run_correct_bs`, `AesGcmDebianAll.Bs.layerA_pf_bs`, `AesGcmDebianAll.Bs.layerL_pf_bs`, `AesGcmDebianAll.Bs.rnd_last_bs` and `AesGcmDebianAll.Bs.rnd_mid_bs`; the proofs of `AesGcmDebianAll.Bs.KC.body_bs`, `AesGcmDebianAll.Bs.Main.big_ok_bs`, `AesGcmDebianAll.Bs.checkA_ok_bs` and `AesGcmDebianAll.Bs.layerA_pf_bs`.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.Defs
/-! # `_bsaes_encrypt8_alt` as a function on vector register files (the Blueprint's model)

The straight-line segments of the bit-sliced code are transcribed (by `gen/gen_ops.py`, from the
disassembly) into lists of `VOp`, a small language whose operations compute exactly what the
corresponding AArch64 vector instructions compute.  `e8run` composes them with the round loop's
control flow.  The machine proof shows the code computes `e8run`; the math proof shows `e8run`
computes AES on eight blocks (`e8run_correct`). -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-- A vector register file (registers `v0`-`v31` at indices `0`-`31`). -/
abbrev VF := Nat → BitVec 128

def upd (V : VF) (d : Nat) (x : BitVec 128) : VF := fun i => if i = d then x else V i

/-- The 16 bytes `l` as a vector register, `l[0]` in the low byte (as `ldr q` loads them). -/
def vOfBytes (l : List (BitVec 8)) : BitVec 128 :=
  l.foldr (fun b acc => (acc <<< 8) ||| b.setWidth 128) 0

/-- The 16 bytes of a vector register, low byte first (inverse of `vOfBytes` on 16 bytes). -/
abbrev bytesOf (v : BitVec 128) : List (BitVec 8) := leBytes 16 v

/-- `TBL Vd.16B, {Vn.16B}, Vm.16B`: byte `i` of the result is byte `idx[i]` of `t`, or `0` when
`idx[i] ≥ 16` (the semantics' loop, specialised to one table register). -/
def vtbl (t idx : BitVec 128) : BitVec 128 := Id.run do
  let mut acc : BitVec 128 := 0#128
  for i in [0:16] do
    let ix := ((idx >>> (i * 8)) &&& 0xff#128).toNat
    let b : BitVec 128 := if ix < 16 then (t >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128
    acc := acc ||| (b <<< (i * 8))
  return acc

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #k`. -/
def vext (n m : BitVec 128) (k : Nat) : BitVec 128 := ((m ++ n) >>> (k * 8)).truncate 128

/-- `USHR Vd.2D, Vn.2D, #k`. -/
def vushr (x : BitVec 128) (k : Nat) : BitVec 128 :=
  (x.extractLsb' 64 64 >>> k) ++ (x.extractLsb' 0 64 >>> k)

/-- `SHL Vd.2D, Vn.2D, #k`. -/
def vshl (x : BitVec 128) (k : Nat) : BitVec 128 :=
  (x.extractLsb' 64 64 <<< k) ++ (x.extractLsb' 0 64 <<< k)

/-- `BSL Vd.16B, Vn.16B, Vm.16B`: `n` where `d` is set, `m` elsewhere. -/
def vbsl (d n m : BitVec 128) : BitVec 128 := ((n ^^^ m) &&& d) ^^^ m

/-- `MOVI Vd.16B, #b`. -/
def rep8 (b : BitVec 8) : BitVec 128 :=
  let d : BitVec 64 := b ++ b ++ b ++ b ++ b ++ b ++ b ++ b
  d ++ d

/-- `CMTST Vd.16B, Vn.16B, Vm.16B`: byte `i` is `0xff` when bytes `i` of `a` and `b` share a set
bit, else `0`. -/
def vcmtst (a b : BitVec 128) : BitVec 128 :=
  vOfBytes ((List.range 16).map fun i =>
    if (a.extractLsb' (8 * i) 8 &&& b.extractLsb' (8 * i) 8) = 0#8 then 0#8 else 0xff#8)

/-- `REV32 Vd.16B, Vn.16B`: the bytes of each 32-bit word reversed. -/
def rv32 (v : BitVec 128) : BitVec 128 :=
  vOfBytes ((List.range 16).map fun i => v.extractLsb' (8 * (4 * (i / 4) + (3 - i % 4))) 8)

/-- The vector operations of the bit-sliced code; `ld d i` loads entry `i` of the segment's
environment (a value read from memory). -/
inductive VOp where
  | eor (d n m : Nat)
  | and_ (d n m : Nat)
  | orr (d n m : Nat)
  | bsl (d n m : Nat)
  | tbl (d n m : Nat)
  | ext (d n m k : Nat)
  | ushr (d n k : Nat)
  | shl (d n k : Nat)
  | movi (d : Nat) (b : BitVec 8)
  | ld (d i : Nat)

def VOp.run (env : Nat → BitVec 128) (V : VF) : VOp → VF
  | .eor d n m => upd V d (V n ^^^ V m)
  | .and_ d n m => upd V d (V n &&& V m)
  | .orr d n m => upd V d (V n ||| V m)
  | .bsl d n m => upd V d (vbsl (V d) (V n) (V m))
  | .tbl d n m => upd V d (vtbl (V n) (V m))
  | .ext d n m k => upd V d (vext (V n) (V m) k)
  | .ushr d n k => upd V d (vushr (V n) k)
  | .shl d n k => upd V d (vshl (V n) k)
  | .movi d b => upd V d (rep8 b)
  | .ld d i => upd V d (env i)

def runOps (env : Nat → BitVec 128) (ops : List VOp) (V : VF) : VF := ops.foldl (VOp.run env) V

-- generated by gen/gen_ops.py from source/disasm/libcrypto-lib-bsaes-armv8.disasm.txt
/-- entry: round-0 key, `tbl` with M0SR, bit-slice (0x6a0-0x80c), 91 ops. -/
def segA : List VOp := [
  .eor 0 0 8, .eor 1 1 8, .eor 2 2 8, .eor 4 4 8, .eor 3 3 8, .eor 5 5 8,
  .tbl 0 0 9, .tbl 1 1 9, .tbl 2 2 9, .tbl 4 4 9, .eor 6 6 8, .eor 7 7 8,
  .tbl 3 3 9, .tbl 5 5 9, .tbl 6 6 9, .ushr 8 0 1, .movi 10 0x55, .tbl 7 7 9,
  .ushr 9 4 1, .movi 16 0x33, .ushr 17 2 1, .eor 8 8 1, .movi 18 0x0f, .ushr 19 6 1,
  .eor 9 9 5, .eor 17 17 3, .and_ 8 8 10, .eor 19 19 7, .and_ 9 9 10, .and_ 17 17 10,
  .eor 1 1 8, .shl 8 8 1, .and_ 10 19 10, .eor 5 5 9, .shl 9 9 1, .eor 3 3 17,
  .shl 17 17 1, .eor 0 0 8, .shl 8 10 1, .eor 7 7 10, .eor 4 4 9, .eor 2 2 17,
  .ushr 9 1 2, .eor 6 6 8, .ushr 8 0 2, .ushr 10 5 2, .ushr 17 4 2, .eor 9 9 3,
  .eor 8 8 2, .eor 10 10 7, .eor 17 17 6, .and_ 9 9 16, .and_ 8 8 16, .and_ 10 10 16,
  .and_ 16 17 16, .eor 3 3 9, .shl 9 9 2, .eor 2 2 8, .shl 8 8 2, .eor 7 7 10,
  .shl 10 10 2, .eor 6 6 16, .shl 16 16 2, .eor 1 1 9, .eor 0 0 8, .eor 5 5 10,
  .eor 4 4 16, .ushr 8 3 4, .ushr 9 2 4, .ushr 10 1 4, .ushr 16 0 4, .eor 8 8 7,
  .eor 9 9 6, .eor 10 10 5, .eor 16 16 4, .and_ 8 8 18, .and_ 9 9 18, .and_ 10 10 18,
  .and_ 16 16 18, .eor 7 7 8, .shl 8 8 4, .eor 6 6 9, .shl 9 9 4, .eor 5 5 10,
  .shl 10 10 4, .eor 4 4 16, .shl 16 16 4, .eor 3 3 8, .eor 2 2 9, .eor 1 1 10,
  .eor 0 0 16]

/-- loop head: add the bit-sliced round key, `tbl` with v28 (0x820-0x86c), 24 ops. -/
def segK : List VOp := [
  .ld 16 0, .ld 17 1, .ld 18 2, .ld 19 3, .ld 8 4, .ld 9 5,
  .eor 0 16 0, .ld 10 6, .eor 1 17 1, .ld 16 7, .eor 2 18 2, .eor 3 19 3,
  .eor 4 8 4, .eor 5 9 5, .eor 6 10 6, .eor 7 16 7, .tbl 0 0 28, .tbl 1 1 28,
  .tbl 2 2 28, .tbl 3 3 28, .tbl 4 4 28, .tbl 5 5 28, .tbl 6 6 28, .tbl 7 7 28]

/-- the S-box gates (0x870-0xa74), 129 ops. -/
def segS : List VOp := [
  .eor 5 5 6, .eor 3 3 0, .eor 2 2 1, .eor 5 5 0, .eor 8 3 7, .eor 6 6 2,
  .eor 7 7 5, .eor 8 8 4, .eor 3 6 3, .eor 4 4 5, .eor 6 1 5, .eor 2 2 7,
  .eor 1 8 1, .eor 8 7 4, .eor 9 3 0, .eor 10 7 6, .eor 16 5 3, .eor 17 6 2,
  .eor 18 5 1, .eor 19 2 4, .eor 20 1 0, .orr 21 8 9, .orr 22 10 16, .eor 23 8 17,
  .eor 24 9 18, .and_ 19 19 20, .orr 20 17 18, .and_ 8 8 9, .and_ 9 17 18, .and_ 17 23 24,
  .and_ 10 10 16, .eor 16 21 19, .eor 18 20 19, .and_ 19 2 1, .and_ 20 6 5, .eor 21 22 17,
  .eor 9 9 10, .eor 10 16 17, .eor 16 18 8, .and_ 17 4 0, .orr 18 7 3, .eor 21 21 8,
  .eor 8 9 8, .eor 9 10 19, .eor 10 3 0, .eor 16 16 17, .eor 17 5 1, .eor 19 21 20,
  .eor 20 8 18, .eor 8 8 18, .eor 18 7 4, .eor 21 9 16, .eor 22 6 2, .and_ 23 9 19,
  .eor 24 10 17, .eor 25 0 1, .eor 26 7 6, .eor 27 18 22, .eor 28 3 5, .eor 29 16 23,
  .eor 30 20 23, .eor 23 20 23, .eor 31 4 2, .bsl 29 19 20, .bsl 30 9 16, .bsl 8 29 23,
  .bsl 20 23 29, .eor 9 30 29, .and_ 5 5 30, .and_ 8 8 30, .and_ 1 1 29, .eor 16 19 20,
  .and_ 2 2 29, .eor 19 9 29, .and_ 17 17 9, .eor 8 8 21, .and_ 20 22 9, .eor 21 29 16,
  .eor 22 29 16, .and_ 23 25 16, .and_ 6 6 19, .eor 25 8 16, .eor 29 30 8, .and_ 4 21 4,
  .and_ 8 28 8, .and_ 0 22 0, .eor 21 23 1, .eor 22 9 25, .eor 9 9 25, .eor 23 25 16,
  .and_ 3 29 3, .and_ 24 24 25, .and_ 25 27 25, .and_ 10 22 10, .and_ 9 9 18, .eor 18 19 23,
  .and_ 19 26 23, .eor 3 5 3, .eor 17 17 24, .eor 10 24 10, .and_ 16 31 16, .eor 20 20 25,
  .eor 9 25 9, .eor 4 2 4, .and_ 7 18 7, .eor 18 19 6, .eor 5 8 5, .eor 0 1 0,
  .eor 1 21 10, .eor 8 3 17, .eor 2 16 2, .eor 3 6 7, .eor 6 18 9, .eor 4 4 20,
  .eor 10 5 10, .eor 0 0 17, .eor 9 2 9, .eor 3 3 20, .eor 7 6 1, .eor 5 8 4,
  .eor 6 10 1, .eor 2 4 0, .eor 4 3 10, .eor 9 9 7, .eor 3 0 5, .eor 0 1 4,
  .eor 1 4 8, .eor 4 9 5, .eor 6 6 3]

/-- MixColumns; loads v28 from env 0 (0xa7c-0xb28), 44 ops. -/
def segM : List VOp := [
  .ext 8 0 0 12, .ext 9 4 4 12, .ld 28 0, .ext 10 6 6 12, .ext 16 1 1 12, .ext 17 3 3 12,
  .ext 18 7 7 12, .eor 0 0 8, .eor 4 4 9, .eor 6 6 10, .ext 19 2 2 12, .ext 20 5 5 12,
  .eor 1 1 16, .eor 3 3 17, .eor 7 7 18, .eor 2 2 19, .eor 16 16 0, .eor 5 5 20,
  .eor 17 17 6, .eor 10 10 4, .ext 0 0 0 8, .eor 9 9 1, .ext 1 1 1 8, .eor 8 8 5,
  .eor 16 16 5, .eor 18 18 3, .eor 19 19 7, .ext 3 3 3 8, .ext 7 7 7 8, .eor 20 20 2,
  .ext 6 6 6 8, .ext 21 5 5 8, .eor 17 17 5, .ext 2 2 2 8, .eor 10 10 5, .ext 22 4 4 8,
  .eor 0 0 8, .eor 1 1 16, .eor 5 7 18, .eor 4 3 17, .eor 3 6 10, .eor 7 21 20,
  .eor 6 2 19, .eor 2 22 9]

/-- last round: un-bit-slice and the last round key from env 0 (0xb40-0xc8c), 84 ops. -/
def segL : List VOp := [
  .ushr 8 0 1, .movi 9 0x55, .ld 10 0, .ushr 16 3 1, .movi 17 0x33, .ushr 18 4 1,
  .movi 19 0x0f, .eor 8 8 1, .ushr 20 2 1, .eor 16 16 7, .eor 18 18 6, .and_ 8 8 9,
  .eor 20 20 5, .and_ 16 16 9, .and_ 18 18 9, .shl 21 8 1, .eor 1 1 8, .and_ 8 20 9,
  .eor 7 7 16, .shl 9 16 1, .eor 6 6 18, .shl 16 18 1, .eor 0 0 21, .shl 18 8 1,
  .eor 5 5 8, .eor 3 3 9, .eor 4 4 16, .ushr 8 1 2, .eor 2 2 18, .ushr 9 0 2,
  .ushr 16 7 2, .ushr 18 3 2, .eor 8 8 6, .eor 9 9 4, .eor 16 16 5, .eor 18 18 2,
  .and_ 8 8 17, .and_ 9 9 17, .and_ 16 16 17, .and_ 17 18 17, .eor 6 6 8, .shl 8 8 2,
  .eor 4 4 9, .shl 9 9 2, .eor 5 5 16, .shl 16 16 2, .eor 2 2 17, .shl 17 17 2,
  .eor 1 1 8, .eor 0 0 9, .eor 7 7 16, .eor 3 3 17, .ushr 8 6 4, .ushr 9 4 4,
  .ushr 16 1 4, .ushr 17 0 4, .eor 8 8 5, .eor 9 9 2, .eor 16 16 7, .eor 17 17 3,
  .and_ 8 8 19, .and_ 9 9 19, .and_ 16 16 19, .and_ 17 17 19, .eor 5 5 8, .shl 8 8 4,
  .eor 2 2 9, .shl 9 9 4, .eor 7 7 16, .shl 16 16 4, .eor 3 3 17, .shl 17 17 4,
  .eor 6 6 8, .eor 4 4 9, .eor 7 7 10, .eor 1 1 16, .eor 3 3 10, .eor 0 0 17,
  .eor 6 6 10, .eor 4 4 10, .eor 2 2 10, .eor 5 5 10, .eor 1 1 10, .eor 0 0 10]


/-! ## Constants of `.rodata` (bytes in memory order) -/

def cSR : BitVec 128 := vOfBytes [0x01, 0x02, 0x03, 0x00, 0x06, 0x07, 0x04, 0x05,
  0x0b, 0x08, 0x09, 0x0a, 0x0c, 0x0d, 0x0e, 0x0f]
def cSRM0 : BitVec 128 := vOfBytes [0x0f, 0x0a, 0x05, 0x00, 0x0e, 0x09, 0x04, 0x03,
  0x0d, 0x08, 0x07, 0x02, 0x0c, 0x0b, 0x06, 0x01]
def cM0SR : BitVec 128 := vOfBytes [0x08, 0x04, 0x00, 0x0c, 0x05, 0x01, 0x0d, 0x09,
  0x02, 0x0e, 0x0a, 0x06, 0x0f, 0x0b, 0x07, 0x03]
def cM0 : BitVec 128 := vOfBytes [0x0c, 0x08, 0x04, 0x00, 0x0d, 0x09, 0x05, 0x01,
  0x0e, 0x0a, 0x06, 0x02, 0x0f, 0x0b, 0x07, 0x03]

/-! ## The model -/

/-- One pass of the round loop after round `i`'s S-box: MixColumns (which loads `cSR`-like
`sr` into `v28`), on the last pass `v28 := srm0`, the round key `K i`, the S-box. -/
def rnd (K : Nat → Nat → BitVec 128) (sr srm0 : BitVec 128) (nr : Nat) (V : VF) (i : Nat) : VF :=
  let V := runOps (fun _ => sr) segM V
  let V := if i + 1 = nr then upd V 28 srm0 else V
  let V := runOps (K i) segK V
  runOps (fun _ => 0) segS V

/-- `_bsaes_encrypt8_alt` with `nr` rounds on the register file `V` (blocks in `v0`-`v7`, the
round-0 key in `v8`, the M0SR mask in `v9`), the bit-sliced round keys `K i j` (round `i`,
plane `j`), the masks `sr`, `srm0` and the last round key `kl`.  The results are in
`v0, v1, v4, v6, v3, v7, v2, v5` (`outReg`). -/
def e8run (nr : Nat) (V : VF) (K : Nat → Nat → BitVec 128) (sr srm0 kl : BitVec 128) : VF :=
  let V := runOps (fun _ => 0) segS (runOps (fun _ => 0) segA V)
  let V := (List.range' 1 (nr - 1)).foldl (rnd K sr srm0 nr) V
  runOps (fun _ => kl) segL V

/-- The register holding block `r`'s result. -/
def outReg (r : Nat) : Nat := [0, 1, 4, 6, 3, 7, 2, 5].getD r 0

/-- Round key `i` of `key` as FIPS 197 bytes. -/
def rk (key : List (BitVec 8)) (i : Nat) : List (BitVec 8) := ((expandedKey key).drop (16 * i)).take 16

/-- Plane `j` of the bit-sliced round key that `_bsaes_key_convert` makes from the round key `k`
as loaded from a C key schedule (`ldr q`): `CMTST` of `TBL(k, M0) ⊕ 0x63…` against `1 << j`. -/
def kplane (k : BitVec 128) (j : Nat) : BitVec 128 :=
  vcmtst (vtbl k cM0 ^^^ rep8 0x63#8) (rep8 (BitVec.ofNat 8 (2 ^ j)))

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Mem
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

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmAllText

/-! ## The environment -/

/-! ## Hooks -/

/-! ## Fetch -/

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Call
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

/-! ## Hooks -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Ops
/-! # `_bsaes_encrypt8_alt`: the vector instructions compute `VOp.run`

`lift V` is the register file `V : Nat → BitVec 128` as the machine's `BitVec 5 → BitVec 128`.
`tr i` translates a decoded vector instruction of the bit-sliced code into a `VOp`; `ex_tr` says
the instruction's execution is `VOp.run` on the lifted register file, with `pc + 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

deriving instance DecidableEq for VOp

/-- The register file `V` as the machine sees it. -/
def lift (V : VF) : BitVec 5 → BitVec 128 := fun b => V b.toNat

/-- The vector instructions of the segments, as `VOp`s. -/
def tr : Instr → Option VOp
  | .simdThreeSame q u size m opc n d =>
    if q = true ∧ opc = 3#5 then
      if u = true ∧ size = 0#2 then some (.eor d.toNat n.toNat m.toNat)
      else if u = false ∧ size = 0#2 then some (.and_ d.toNat n.toNat m.toNat)
      else if u = false ∧ size = 2#2 then some (.orr d.toNat n.toNat m.toNat)
      else if u = true ∧ size = 1#2 then some (.bsl d.toNat n.toNat m.toNat)
      else none
    else none
  | .simdTbl q m len tbx n d =>
    if q = true ∧ len = 0#2 ∧ tbx = false then some (.tbl d.toNat n.toNat m.toNat) else none
  | .simdExt q m imm4 n d => if q = true then some (.ext d.toNat n.toNat m.toNat imm4.toNat) else none
  | .simdImmShift q op immh immb opc n d =>
    if q = true ∧ op = true ∧ immh = 0xf#4 ∧ opc = 0#5 then
      if immb = 7#3 then some (.ushr d.toNat n.toNat 1)
      else if immb = 6#3 then some (.ushr d.toNat n.toNat 2)
      else if immb = 4#3 then some (.ushr d.toNat n.toNat 4)
      else none
    else if q = true ∧ op = false ∧ immh = 8#4 ∧ opc = 0xa#5 then
      if immb = 1#3 then some (.shl d.toNat n.toNat 1)
      else if immb = 2#3 then some (.shl d.toNat n.toNat 2)
      else if immb = 4#3 then some (.shl d.toNat n.toNat 4)
      else none
    else if q = true ∧ op = false ∧ immh = 0#4 ∧ opc = 0x1c#5 then some (.movi d.toNat (immb ++ n))
    else none
  | _ => none

/-! ## Lane computations -/


/-! ## Execution of each shape -/


end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Code
/-! # `_bsaes_encrypt8_alt`: the code (text offset 0x11fa0 = 73632, 381 words) and straight-line blocks

The function is `libcrypto-lib-bsaes-armv8.o` offsets 0x6a0-0xc90; that object's text sits at
0x11900 of the library's text block, so the entry is `pl.base + 73632`. Instruction `k` is at
`A pl k`. `run_block` runs a block of words that `chk` translates to a `VOp` list. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

abbrev F : Nat := 73632

def words : List (BitVec 32) := [
  0x6e281c00#32,
  0x6e281c21#32,
  0xd100054a#32,
  0x6e281c42#32,
  0x6e281c84#32,
  0x6e281c63#32,
  0x6e281ca5#32,
  0x4e090000#32,
  0x4e090021#32,
  0x4e090042#32,
  0x4e090084#32,
  0x6e281cc6#32,
  0x6e281ce7#32,
  0x4e090063#32,
  0x4e0900a5#32,
  0x4e0900c6#32,
  0x6f7f0408#32,
  0x4f02e6aa#32,
  0x4e0900e7#32,
  0x6f7f0489#32,
  0x4f01e670#32,
  0x6f7f0451#32,
  0x6e211d08#32,
  0x4f00e5f2#32,
  0x6f7f04d3#32,
  0x6e251d29#32,
  0x6e231e31#32,
  0x4e2a1d08#32,
  0x6e271e73#32,
  0x4e2a1d29#32,
  0x4e2a1e31#32,
  0x6e281c21#32,
  0x4f415508#32,
  0x4e2a1e6a#32,
  0x6e291ca5#32,
  0x4f415529#32,
  0x6e311c63#32,
  0x4f415631#32,
  0x6e281c00#32,
  0x4f415548#32,
  0x6e2a1ce7#32,
  0x6e291c84#32,
  0x6e311c42#32,
  0x6f7e0429#32,
  0x6e281cc6#32,
  0x6f7e0408#32,
  0x6f7e04aa#32,
  0x6f7e0491#32,
  0x6e231d29#32,
  0x6e221d08#32,
  0x6e271d4a#32,
  0x6e261e31#32,
  0x4e301d29#32,
  0x4e301d08#32,
  0x4e301d4a#32,
  0x4e301e30#32,
  0x6e291c63#32,
  0x4f425529#32,
  0x6e281c42#32,
  0x4f425508#32,
  0x6e2a1ce7#32,
  0x4f42554a#32,
  0x6e301cc6#32,
  0x4f425610#32,
  0x6e291c21#32,
  0x6e281c00#32,
  0x6e2a1ca5#32,
  0x6e301c84#32,
  0x6f7c0468#32,
  0x6f7c0449#32,
  0x6f7c042a#32,
  0x6f7c0410#32,
  0x6e271d08#32,
  0x6e261d29#32,
  0x6e251d4a#32,
  0x6e241e10#32,
  0x4e321d08#32,
  0x4e321d29#32,
  0x4e321d4a#32,
  0x4e321e10#32,
  0x6e281ce7#32,
  0x4f445508#32,
  0x6e291cc6#32,
  0x4f445529#32,
  0x6e2a1ca5#32,
  0x4f44554a#32,
  0x6e301c84#32,
  0x4f445610#32,
  0x6e281c63#32,
  0x6e291c42#32,
  0x6e2a1c21#32,
  0x6e301c00#32,
  0x14000018#32,
  0xd503201f#32,
  0xd503201f#32,
  0xd503201f#32,
  0x4cdf2130#32,
  0xacc12528#32,
  0x6e201e00#32,
  0x3cc1052a#32,
  0x6e211e21#32,
  0x3cc10530#32,
  0x6e221e42#32,
  0x6e231e63#32,
  0x6e241d04#32,
  0x6e251d25#32,
  0x6e261d46#32,
  0x6e271e07#32,
  0x4e1c0000#32,
  0x4e1c0021#32,
  0x4e1c0042#32,
  0x4e1c0063#32,
  0x4e1c0084#32,
  0x4e1c00a5#32,
  0x4e1c00c6#32,
  0x4e1c00e7#32,
  0x6e261ca5#32,
  0x6e201c63#32,
  0xf100054a#32,
  0x6e211c42#32,
  0x6e201ca5#32,
  0x6e271c68#32,
  0x6e221cc6#32,
  0x6e251ce7#32,
  0x6e241d08#32,
  0x6e231cc3#32,
  0x6e251c84#32,
  0x6e251c26#32,
  0x6e271c42#32,
  0x6e211d01#32,
  0x6e241ce8#32,
  0x6e201c69#32,
  0x6e261cea#32,
  0x6e231cb0#32,
  0x6e221cd1#32,
  0x6e211cb2#32,
  0x6e241c53#32,
  0x6e201c34#32,
  0x4ea91d15#32,
  0x4eb01d56#32,
  0x6e311d17#32,
  0x6e321d38#32,
  0x4e341e73#32,
  0x4eb21e34#32,
  0x4e291d08#32,
  0x4e321e29#32,
  0x4e381ef1#32,
  0x4e301d4a#32,
  0x6e331eb0#32,
  0x6e331e92#32,
  0x4e211c53#32,
  0x4e251cd4#32,
  0x6e311ed5#32,
  0x6e2a1d29#32,
  0x6e311e0a#32,
  0x6e281e50#32,
  0x4e201c91#32,
  0x4ea31cf2#32,
  0x6e281eb5#32,
  0x6e281d28#32,
  0x6e331d49#32,
  0x6e201c6a#32,
  0x6e311e10#32,
  0x6e211cb1#32,
  0x6e341eb3#32,
  0x6e321d14#32,
  0x6e321d08#32,
  0x6e241cf2#32,
  0x6e301d35#32,
  0x6e221cd6#32,
  0x4e331d37#32,
  0x6e311d58#32,
  0x6e211c19#32,
  0x6e261cfa#32,
  0x6e361e5b#32,
  0x6e251c7c#32,
  0x6e371e1d#32,
  0x6e371e9e#32,
  0x6e371e97#32,
  0x6e221c9f#32,
  0x6e741e7d#32,
  0x6e701d3e#32,
  0x6e771fa8#32,
  0x6e7d1ef4#32,
  0x6e3d1fc9#32,
  0x4e3e1ca5#32,
  0x4e3e1d08#32,
  0x4e3d1c21#32,
  0x6e341e70#32,
  0x4e3d1c42#32,
  0x6e3d1d33#32,
  0x4e291e31#32,
  0x6e351d08#32,
  0x4e291ed4#32,
  0x6e301fb5#32,
  0x6e301fb6#32,
  0x4e301f37#32,
  0x4e331cc6#32,
  0x6e301d19#32,
  0x6e281fdd#32,
  0x4e241ea4#32,
  0x4e281f88#32,
  0x4e201ec0#32,
  0x6e211ef5#32,
  0x6e391d36#32,
  0x6e391d29#32,
  0x6e301f37#32,
  0x4e231fa3#32,
  0x4e391f18#32,
  0x4e391f79#32,
  0x4e2a1eca#32,
  0x4e321d29#32,
  0x6e371e72#32,
  0x4e371f53#32,
  0x6e231ca3#32,
  0x6e381e31#32,
  0x6e2a1f0a#32,
  0x4e301ff0#32,
  0x6e391e94#32,
  0x6e291f29#32,
  0x6e241c44#32,
  0x4e271e47#32,
  0x6e261e72#32,
  0x6e251d05#32,
  0x6e201c20#32,
  0x6e2a1ea1#32,
  0x6e311c68#32,
  0x6e221e02#32,
  0x6e271cc3#32,
  0x6e291e46#32,
  0x6e341c84#32,
  0x6e2a1caa#32,
  0x6e311c00#32,
  0x6e291c49#32,
  0x6e341c63#32,
  0x6e211cc7#32,
  0x6e241d05#32,
  0x6e211d46#32,
  0x6e201c82#32,
  0x6e2a1c64#32,
  0x6e271d29#32,
  0x6e251c03#32,
  0x6e241c20#32,
  0x6e281c81#32,
  0x6e251d24#32,
  0x6e231cc6#32,
  0x54000643#32,
  0x6e006008#32,
  0x6e046089#32,
  0x3dc0017c#32,
  0x6e0660ca#32,
  0x6e016030#32,
  0x6e036071#32,
  0x6e0760f2#32,
  0x6e281c00#32,
  0x6e291c84#32,
  0x6e2a1cc6#32,
  0x6e026053#32,
  0x6e0560b4#32,
  0x6e301c21#32,
  0x6e311c63#32,
  0x6e321ce7#32,
  0x6e331c42#32,
  0x6e201e10#32,
  0x6e341ca5#32,
  0x6e261e31#32,
  0x6e241d4a#32,
  0x6e004000#32,
  0x6e211d29#32,
  0x6e014021#32,
  0x6e251d08#32,
  0x6e251e10#32,
  0x6e231e52#32,
  0x6e271e73#32,
  0x6e034063#32,
  0x6e0740e7#32,
  0x6e221e94#32,
  0x6e0640c6#32,
  0x6e0540b5#32,
  0x6e251e31#32,
  0x6e024042#32,
  0x6e251d4a#32,
  0x6e044096#32,
  0x6e281c00#32,
  0x6e301c21#32,
  0x6e321ce5#32,
  0x6e311c64#32,
  0x6e2a1cc3#32,
  0x6e341ea7#32,
  0x6e331c46#32,
  0x6e291ec2#32,
  0x54ffe7a1#32,
  0x3cc10d7c#32,
  0x17ffff3b#32,
  0xd503201f#32,
  0xd503201f#32,
  0x6f7f0408#32,
  0x4f02e6a9#32,
  0x3dc0012a#32,
  0x6f7f0470#32,
  0x4f01e671#32,
  0x6f7f0492#32,
  0x4f00e5f3#32,
  0x6e211d08#32,
  0x6f7f0454#32,
  0x6e271e10#32,
  0x6e261e52#32,
  0x4e291d08#32,
  0x6e251e94#32,
  0x4e291e10#32,
  0x4e291e52#32,
  0x4f415515#32,
  0x6e281c21#32,
  0x4e291e88#32,
  0x6e301ce7#32,
  0x4f415609#32,
  0x6e321cc6#32,
  0x4f415650#32,
  0x6e351c00#32,
  0x4f415512#32,
  0x6e281ca5#32,
  0x6e291c63#32,
  0x6e301c84#32,
  0x6f7e0428#32,
  0x6e321c42#32,
  0x6f7e0409#32,
  0x6f7e04f0#32,
  0x6f7e0472#32,
  0x6e261d08#32,
  0x6e241d29#32,
  0x6e251e10#32,
  0x6e221e52#32,
  0x4e311d08#32,
  0x4e311d29#32,
  0x4e311e10#32,
  0x4e311e51#32,
  0x6e281cc6#32,
  0x4f425508#32,
  0x6e291c84#32,
  0x4f425529#32,
  0x6e301ca5#32,
  0x4f425610#32,
  0x6e311c42#32,
  0x4f425631#32,
  0x6e281c21#32,
  0x6e291c00#32,
  0x6e301ce7#32,
  0x6e311c63#32,
  0x6f7c04c8#32,
  0x6f7c0489#32,
  0x6f7c0430#32,
  0x6f7c0411#32,
  0x6e251d08#32,
  0x6e221d29#32,
  0x6e271e10#32,
  0x6e231e31#32,
  0x4e331d08#32,
  0x4e331d29#32,
  0x4e331e10#32,
  0x4e331e31#32,
  0x6e281ca5#32,
  0x4f445508#32,
  0x6e291c42#32,
  0x4f445529#32,
  0x6e301ce7#32,
  0x4f445610#32,
  0x6e311c63#32,
  0x4f445631#32,
  0x6e281cc6#32,
  0x6e291c84#32,
  0x6e2a1ce7#32,
  0x6e301c21#32,
  0x6e2a1c63#32,
  0x6e311c00#32,
  0x6e2a1cc6#32,
  0x6e2a1c84#32,
  0x6e2a1c42#32,
  0x6e2a1ca5#32,
  0x6e2a1c21#32,
  0x6e2a1c00#32,
  0xd65f03c0#32]

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- The capability bits of the function. -/
abbrev fbits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

def noMidr : Instr → Bool
  | .sysReg true r _ => r != V2.midrSysReg
  | _ => true

def gateB (i : Instr) : Bool := (V2.baseReqs i).all (fun b => decide (b ∈ fbits)) && noMidr i

/-- The words decode to gated instructions that translate to `VOp`s. -/
def chk : List (BitVec 32) → Option (List VOp)
  | [] => some []
  | w :: ws => (decode w).bind fun i =>
      if gateB i then (tr i).bind fun op => (chk ws).map (op :: ·) else none

end

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Seg
/-! # `_bsaes_encrypt8_alt`: the segments as `Reach` steps -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## The scalar and load instructions -/

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Loop
/-! # `_bsaes_encrypt8_alt`: the round loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Arithmetic and flags -/

/-! ## Environments -/

/-- Every load of `op` reads an environment entry below `n`. -/
def ldLt (n : Nat) : VOp → Bool
  | .ld _ i => decide (i < n)
  | _ => true

/-! ## The model's states at the loop's exit test -/

/-- After the entry segment and the first S-box. -/
def W0 (V0 : VF) : VF := runOps (fun _ => 0) segS (runOps (fun _ => 0) segA V0)

/-- After pass `i` of the loop. -/
def W (K : Nat → Nat → BitVec 128) (sr srm0 : BitVec 128) (nr : Nat) (V0 : VF) (i : Nat) : VF :=
  (List.range' 1 i).foldl (rnd K sr srm0 nr) (W0 V0)

/-! ## The loop -/

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCCode
/-! # `_bsaes_key_convert`: the code (text offset 0x125a0 = 75168, 39 words) and its relocations

The function is `libcrypto-lib-bsaes-armv8.o` offsets 0xca0-0xd38; that object's text sits at
0x11900 of the library's text block, so the entry is `pl.base + 75168`. Instruction `k` is at
`A pl k`. Words 0-1 (`adrp x11; add x11`, `.rodata+0x70`) and 36-37 (`.rodata+0x60`) are
relocated against `_bsaes_consts`, the bit-sliced code's `.rodata` (`bsRo pl`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

abbrev F : Nat := 75168

def words : List (BitVec 32) := [
  0x9000000b#32, 0x9100016b#32, 0x3cc10520#32, 0x3dc00161#32, 0x3cc1052f#32, 0x4f03e467#32,
  0x4f00e430#32, 0x4f00e451#32, 0x4f00e492#32, 0x4f00e513#32, 0x4f00e614#32, 0x4f01e415#32,
  0x4f02e416#32, 0x4f04e417#32, 0x6e200800#32, 0xd100054a#32, 0x3c810620#32, 0xd503201f#32,
  0xd503201f#32, 0xd503201f#32, 0x4e0101e0#32, 0x3cc1052f#32, 0x6e271c00#32, 0x4e308c18#32,
  0x4e318c19#32, 0x4e328c1a#32, 0x4e338c1b#32, 0x4e348c1c#32, 0x4e358c1d#32, 0x4e368c1e#32,
  0x4e378c1f#32, 0xd100054a#32, 0x4c9f2238#32, 0x4c9f223c#32, 0xb5fffe4a#32, 0x6e2009ef#32,
  0x9000000b#32, 0x9100016b#32, 0xd65f03c0#32]

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

/-! ## The `adrp`/`add` pairs against `_bsaes_consts` -/

abbrev bsym : String := "_bsaes_consts [libcrypto_lib_bsaes_armv8]"

/-- The placed address of the bit-sliced code's read-only constants (`.rodata` of
`libcrypto-lib-bsaes-armv8.o`, the data object `_bsaes_consts`, 192 bytes). -/
def bsRo (pl : Placement) : BitVec 64 := pl.ρ bsym

/-- The bytes of `_bsaes_consts`. -/
abbrev roBytes : List (BitVec 8) := opensslDebianAesGcmAllPlacedData10

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCMem
/-! # `_bsaes_key_convert`: memory facts and the read-only constants

* the stores of the function are `AesGcmPlain.writeBlocks` of consecutive 16-byte blocks;
* permissions, `lazyFree` bits and so `canRead`/`canWrite` are unchanged by them (the stored area
  is readable, so it was not `lazyFree`);
* the reads of `_bsaes_consts` (`bsRo pl`) that the function and its caller make. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

/-! ## Permissions -/

/-! ## Blocks of stores -/

/-! ## `_bsaes_consts` -/

/-- `x11` after `_bsaes_key_convert`: `.rodata + 0x60` of the bit-sliced code. -/
def kcX11 (pl : Placement) : BitVec 64 := bsRo pl + 96#64

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCLoop
/-! # `_bsaes_key_convert`: the loop and the tail

The output area at `x17` is filled with 16-byte blocks: block `0` is `rv32 (C 0)`, block
`1 + 8 (i - 1) + j` is `kplane (C i) j` (`blk C`). After `k` passes of the loop the memory is
`writeBlocks m0 x17 (blk C) (1 + 8 k)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- Block `t` of the converted key schedule. -/
def blk (C : Nat → BitVec 128) (t : Nat) : BitVec 128 :=
  if t = 0 then rv32 (C 0) else kplane (C ((t - 1) / 8 + 1)) ((t - 1) % 8)

/-- The vector registers the function leaves unchanged (`v2`-`v6`, `v8`-`v14`). -/
def vk (j : BitVec 5) : Bool := (2 ≤ j.toNat && j.toNat ≤ 6) || (8 ≤ j.toNat && j.toNat ≤ 14)

/-- The general registers the function leaves unchanged (all but `x9`, `x10`, `x11`, `x17`). -/
def gk (j : BitVec 5) : Bool := j != 9#5 && j != 10#5 && j != 11#5 && j != 17#5

/-- The vector registers at the loop head: the `M0` mask in `v1`, `0x63…` in `v7`, the bit masks
`1 << j` in `v16 + j`, the next round key `c15` in `v15`, and the kept registers. -/
structure VI (V0 v : BitVec 5 → BitVec 128) (c15 : BitVec 128) : Prop where
  v1 : v 1#5 = cM0
  v7 : v 7#5 = rep8 0x63#8
  v15 : v 15#5 = c15
  m0 : v 16#5 = rep8 1#8
  m1 : v 17#5 = rep8 2#8
  m2 : v 18#5 = rep8 4#8
  m3 : v 19#5 = rep8 8#8
  m4 : v 20#5 = rep8 0x10#8
  m5 : v 21#5 = rep8 0x20#8
  m6 : v 22#5 = rep8 0x40#8
  m7 : v 23#5 = rep8 0x80#8
  keep : ∀ j, vk j = true → v j = V0 j

/-! ## The memory during the run -/

section mem
variable {m0 : Memory} {x9 x17 : BitVec 64} {nr : Nat} {C : Nat → BitVec 128}

/-- The facts about the entry memory the run needs. -/
structure MI (m0 : Memory) (x9 x17 : BitVec 64) (nr : Nat) (C : Nat → BitVec 128) : Prop where
  bound : nr < 2 ^ 32
  two : 2 ≤ nr
  r9 : E8.Rd m0 x9 (16 * (nr + 1))
  key : ∀ i, i ≤ nr → m0.read128 (x9 + BitVec.ofNat 64 (16 * i)) = C i
  r17 : E8.Rd m0 x17 (16 * (1 + 8 * (nr - 1)))
  w17 : Wr m0 x17 (16 * (1 + 8 * (nr - 1)))
  disj : ∀ i, i < 16 * (nr + 1) → ∀ t, t < 16 * (1 + 8 * (nr - 1)) →
    x9 + BitVec.ofNat 64 i ≠ x17 + BitVec.ofNat 64 t

end mem

/-! ## The loop -/

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

def rvq (q : Nat) : Nat := 4 * (q / 4) + (3 - q % 4)

/-! ## Byte lists -/

def srIdx (i : Nat) : Nat := i % 4 + 4 * ((i / 4 + i % 4) % 4)

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathLin
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
/-! # A symbolic GF(2)-linear evaluator for the vector segments

Each register bit is tracked as an optional linear form: a `Nat` whose set bits name the
variables XORed together (variable `128 n + i` is bit `i` of the input register `n`, variable
`4096 + 128 j + i` is bit `i` of the environment entry `j`, variable `CI` is the constant `1`).
`none` means "unknown".  `symRun` is computed by the kernel; `symRun_sound` relates it to
`runOps`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def CI : Nat := 8000
def NV : Nat := 8192
@[irreducible] def CF : Nat := 2 ^ CI

abbrev SReg := List (Option Nat)
abbrev SSt := List SReg

/-- The value of the linear form `f` (variables below `N`) under the assignment `σ`. -/
def evalF (σ : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | N + 1, f => evalF σ N f ^^ (f.testBit N && σ N)

/-- The assignment given by the input registers `V0` and the environment `env`. -/
def sig (V0 : VF) (env : Nat → BitVec 128) (v : Nat) : Bool :=
  if v = CI then true
  else if v < 4096 then (V0 (v / 128)).getLsbD (v % 128)
  else (env ((v - 4096) / 128)).getLsbD (v % 128)

abbrev ev (V0 : VF) (env : Nat → BitVec 128) (f : Nat) : Bool := evalF (sig V0 env) NV f

/-! ## The symbolic operations -/

def gt (S : SSt) (n i : Nat) : Option Nat := (S.getD n []).getD i none

def mkR (f : Nat → Option Nat) : SReg := (List.range 128).map f

def oxor : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a ^^^ b)
  | _, _ => none

def oand : Option Nat → Option Nat → Option Nat
  | some a, some b =>
    if a = 0 ∨ b = 0 then some 0 else if a = CF then some b else if b = CF then some a else none
  | _, _ => none

/-- A known constant bit. -/
def cbool : Option Nat → Option Bool
  | some f => if f = 0 then some false else if f = CF then some true else none
  | none => none

/-- The index byte `q` of a symbolic register, when all its bits are known constants. -/
def decodeIx (r : SReg) (q : Nat) : Option Nat := do
  let b0 ← cbool (r.getD (8 * q) none)
  let b1 ← cbool (r.getD (8 * q + 1) none)
  let b2 ← cbool (r.getD (8 * q + 2) none)
  let b3 ← cbool (r.getD (8 * q + 3) none)
  let b4 ← cbool (r.getD (8 * q + 4) none)
  let b5 ← cbool (r.getD (8 * q + 5) none)
  let b6 ← cbool (r.getD (8 * q + 6) none)
  let b7 ← cbool (r.getD (8 * q + 7) none)
  pure (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat +
    64 * b6.toNat + 128 * b7.toNat)

def symOp (S : SSt) : VOp → SSt
  | .eor d n m => S.set d (mkR fun i => oxor (gt S n i) (gt S m i))
  | .and_ d n m => S.set d (mkR fun i => oand (gt S n i) (gt S m i))
  | .orr d _ _ => S.set d (mkR fun _ => none)
  | .bsl d _ _ => S.set d (mkR fun _ => none)
  | .tbl d n m =>
    let r := S.getD m []
    S.set d (mkR fun i => match decodeIx r (i / 8) with
      | some ix => if ix < 16 then gt S n (8 * ix + i % 8) else some 0
      | none => none)
  | .ext d n m k =>
    S.set d (mkR fun i => if i + 8 * k < 128 then gt S n (i + 8 * k) else gt S m (i + 8 * k - 128))
  | .ushr d n k => S.set d (mkR fun i => if i % 64 + k < 64 then gt S n (i + k) else some 0)
  | .shl d n k => S.set d (mkR fun i => if k ≤ i % 64 then gt S n (i - k) else some 0)
  | .movi d b => S.set d (mkR fun i => some (if b.getLsbD (i % 8) then CF else 0))
  | .ld d j => S.set d (mkR fun i => if j < 8 then some (2 ^ (4096 + 128 * j + i)) else none)

def symRun (ops : List VOp) (S : SSt) : SSt := ops.foldl symOp S

/-! ## Soundness -/

/-- Every known form of `S` is the corresponding bit of `V`. -/
def Sound (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) : Prop :=
  ∀ n i f, gt S n i = some f → i < 128 ∧ (V n).getLsbD i = ev V0 env f

/-! ## Initial states -/

def varR (n : Nat) : SReg := mkR fun i => some (2 ^ (128 * n + i))
def constR (c : BitVec 128) : SReg := mkR fun i => some (if c.getLsbD i then CF else 0)
def noneR : SReg := mkR fun _ => none

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathDefs
/-! # The Blueprint's definitions (verbatim from `MathBP.lean`, which cannot be imported here
because `Math.lean` restates its theorems under the same names). -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def qmap (p : Nat) : Nat := [15, 11, 7, 3, 14, 10, 6, 2, 13, 9, 5, 1, 12, 8, 4, 0].getD p 0

def sboxRegs : List Nat := [0, 1, 4, 6, 3, 7, 2, 5]

/-- The planes `regs` of `V` hold the states `S` under the byte map `π`. -/
def Rep (π : Nat → Nat) (regs : List Nat) (V : VF) (S : Nat → List (BitVec 8)) : Prop :=
  ∀ j, j < 8 → ∀ p, p < 16 → ∀ r, r < 8 →
    (V (regs.getD j 0)).getLsbD (8 * p + r) = ((S r).getD (π p) 0).getLsbD j

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathA
/-! # `layerA_pf`: round-0 key, `TBL` with M0SR, bit-slice -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def initA : SSt := (List.range 32).map fun n =>
  if n < 9 then varR n else if n = 9 then constR cM0SR else noneR

/-- Expected form of plane `j`, bit `i = 8 p + r`: bit `j` of byte `srIdx (qmap p)` of block `r`
XOR the same bit of the key (both in `REV32` position). -/
def EA (j i : Nat) : Nat :=
  let pos := 8 * rvq (srIdx (qmap (i / 8))) + j
  2 ^ (128 * (i % 8) + pos) ^^^ 2 ^ (128 * 8 + pos)

def checkA : Bool :=
  let S := symRun segA initA
  (List.range 8).all fun j => (List.range 128).all fun i => decide (gt S j i = some (EA j i))

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathK
/-! # `layerK_pf`, `layerKL_pf`: the round key and `TBL` with `SR` / `SRM0` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def initK (c : BitVec 128) : SSt := (List.range 32).map fun n =>
  if n < 8 then varR n else if n = 28 then constR c else noneR

/-- Byte `p` of the mask `c`. -/
def cb (c : BitVec 128) (p : Nat) : Nat := (c.extractLsb' (8 * p) 8).toNat

def EK (c : BitVec 128) (j i : Nat) : Nat :=
  let pos := 8 * cb c (i / 8) + i % 8
  2 ^ (128 * j + pos) ^^^ 2 ^ (4096 + 128 * j + pos)

def checkK (c : BitVec 128) : Bool :=
  let S := symRun segK (initK c)
  (List.range 8).all fun j => (List.range 128).all fun i => decide (gt S j i = some (EK c j i))

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathL
/-! # `layerL_pf`: un-bit-slice and the last round key -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def initL : SSt := (List.range 32).map fun n => if n < 8 then varR n else noneR

/-- Bit `i = 8 q + j` of block `r`'s output: bit `j` of byte `q` (plane `sboxRegs j`, byte `q`,
bit `r`) XOR bit `i` of the key. -/
def EL (r i : Nat) : Nat :=
  2 ^ (128 * sboxRegs.getD (i % 8) 0 + (8 * (i / 8) + r)) ^^^ 2 ^ (4096 + 128 * 0 + i)

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathM
/-! # `layerM_pf`: MixColumns on the planes -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

def initM : SSt := (List.range 32).map fun n => if n < 8 then varR n else noneR

/-- The variable for bit `j'` of byte `idx` of block `r` (layout `Rep qmap sboxRegs`). -/
def tvar (j' idx r : Nat) : Nat := 2 ^ (128 * sboxRegs.getD j' 0 + (8 * qmap idx + r))

/-- Bit `j` of `xtimes` of byte `idx` of block `r`. -/
def xtF (idx r j : Nat) : Nat :=
  (if 1 ≤ j then tvar (j - 1) idx r else 0) ^^^ (if (27 : Nat).testBit j then tvar 7 idx r else 0)

def EM (j i : Nat) : Nat :=
  let r := i % 8
  let q := qmap (i / 8)
  let ix := fun k => 4 * (q / 4) + (q % 4 + k) % 4
  xtF (ix 0) r j ^^^ (xtF (ix 1) r j ^^^ tvar j (ix 1) r) ^^^ tvar j (ix 2) r ^^^ tvar j (ix 3) r

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathS
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
/-! # `layerS_pf`: the S-box gates, by truth tables

`segS` only uses bitwise operations, so at every bit position the registers are Boolean
functions of the eight input bits at that position; we track them as 256-bit truth tables. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

abbrev TSt := List (Option Nat)

def tget (S : TSt) (n : Nat) : Option Nat := S.getD n none

def o2 (g : Nat → Nat → Nat) : Option Nat → Option Nat → Option Nat
  | some a, some b => some (g a b)
  | _, _ => none

def o3 (g : Nat → Nat → Nat → Nat) : Option Nat → Option Nat → Option Nat → Option Nat
  | some a, some b, some c => some (g a b c)
  | _, _, _ => none

def VOp.dst : VOp → Nat
  | .eor d _ _ => d
  | .and_ d _ _ => d
  | .orr d _ _ => d
  | .bsl d _ _ => d
  | .tbl d _ _ => d
  | .ext d _ _ _ => d
  | .ushr d _ _ => d
  | .shl d _ _ => d
  | .movi d _ => d
  | .ld d _ => d

/-- At bit position `i`, the known truth tables of `S`, read at `x`, are the bits of `V`. -/
def TSound (x i : Nat) (S : TSt) (V : VF) : Prop :=
  ∀ n f, tget S n = some f → (V n).getLsbD i = f.testBit x

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.CaesMath.KeyMath
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

abbrev Word := List (BitVec 8)

end AesGcmDebianAll.CaesKey
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathE
/-! # `e8run_correct_pf`: assembling the layers into FIPS 197 `cipher` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## Byte-list algebra -/

/-! ## FIPS 197 `cipher` as a recursion -/

def fst (key b : List (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => xorBytes b (rk key 0)
  | j + 1 => xorBytes (mixColumns (shiftRows (subBytes (fst key b j)))) (rk key (j + 1))

/-! ## Register-file bookkeeping -/

/-! ## The result -/

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainDefs
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the data of a run and the loop invariants

The function is `libcrypto-lib-bsaes-armv8.o` offset `0x10a0`, text-block offset
`0x11900 + 0x10a0 = 76192`; `Af pl k` is the address of byte `k` of the function (object offset
`0x10a0 + k`).

* blocks `< 8` (`b.lo 0x1278`): a 96-byte frame and a loop calling `AES_encrypt` on the counter
  block at `sp + 0x50` (`SInv` at `0x12a8`, `SExit` at `0x12dc`);
* blocks `≥ 8`: an 80-byte save area, the bit-sliced key schedule at `T = sp₀ - (128 nr - 16)`
  (`_bsaes_key_convert`), then a loop of `_bsaes_encrypt8_alt` on 8 counters (`BigInv` at `0x1120`,
  `BigMid` at `0x1158` after the call, `BigExit` at `0x124c`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

/-! ## Addresses -/

/-- Text-block offset of `ossl_bsaes_ctr32_encrypt_blocks`. -/
abbrev F0 : Nat := 76192
/-- Text-block offset of `_bsaes_key_convert`. -/
abbrev KCoff : Nat := 75168
/-- Text-block offset of `_bsaes_encrypt8_alt`. -/
abbrev E8off : Nat := 73632

/-- Byte `k` of the function. -/
def Af (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F0 + k)

/-- The placed `_bsaes_consts` (the bsaes `.rodata`). -/
def cst (pl : Placement) : BitVec 64 := pl.ρ "_bsaes_consts [libcrypto_lib_bsaes_armv8]"

/-- The capability bits the function needs. -/
abbrev Bits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

/-- The frame of the contract for `nr` rounds. -/
def frB (nr : Nat) : Nat := 128 * nr - 16

/-- The contract's frame as a function of the key length. -/
def frK (kl : Nat) : Nat := 128 * rounds kl - 16

/-! ## GCTR block by block (as `AesGcmDebian.Ctr` of the `aes_v8` proofs, which cannot be imported
beside the bsaes modules) -/

/-- Output block `i`: the input block XORed with the encrypted counter `inc32^i(icb)`. -/
def outBlk (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (i : Nat) :
    List (BitVec 8) :=
  xorBytes ((x.drop (16 * i)).take 16) (encrypt key (bytesOfBlock (incN i icb)))

/-- The first `n` output blocks. -/
def out (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat) :
    List (BitVec 8) :=
  (List.range n).flatMap (outBlk key icb x)

/-! ## Values -/

/-- Lane 3 (bits 96-127) of a vector register advanced by `j` (`ADD .4S` with `j` in lane 3). -/
def addTop (v : BitVec 128) (j : Nat) : BitVec 128 :=
  (v.extractLsb' 96 32 + BitVec.ofNat 32 j) ++ v.extractLsb' 0 96

/-- The vector `(0, 0, 0, j)` of 32-bit lanes. -/
def lane (j : Nat) : BitVec 128 := BitVec.ofNat 128 (j * 2 ^ 96)

/-- Round key `i` as `ldr q` loads it from a key schedule `ks` in memory. -/
def ksC (ks : List (BitVec 8)) (i : Nat) : BitVec 128 := vOfBytes ((ks.drop (16 * i)).take 16)

/-- The bit-sliced round keys `1 … nr-1` (8 planes each) of `_bsaes_key_convert`. -/
def planes (nr : Nat) (C : Nat → BitVec 128) : List (BitVec 8) :=
  (List.range (nr - 1)).flatMap fun i => (List.range 8).flatMap fun j => bytesOf (kplane (C (i + 1)) j)

/-- What `_bsaes_key_convert` writes at `x17` from the round keys `C`. -/
def kcImage (nr : Nat) (C : Nat → BitVec 128) : List (BitVec 8) :=
  bytesOf (rv32 (C 0)) ++ planes nr C

/-- The key area once the ctr32 setup is done (round-0 key re-`rev32`'d, the last key `⊕ 0x63`). -/
def kimgC (nr : Nat) (C : Nat → BitVec 128) : List (BitVec 8) :=
  bytesOf (rv32 (rv32 (C 0))) ++ planes nr C ++ bytesOf (rep8 0x63#8 ^^^ rv32 (C nr))

/-- The 80-byte save area of the 8-block path: `x29, x30, d8 … d15`. -/
def bsave (s0 : State) : List (BitVec 8) :=
  unpack64 (s0.regs.regs 29#5) ++ unpack64 (s0.regs.regs 30#5) ++
    (List.range 8).flatMap fun i => unpack64 ((s0.vregs.regs (BitVec.ofNat 5 (8 + i))).truncate 64)

/-- The first 56 bytes of the small path's 64-byte save area: `x29, x30, x19 … x23`. -/
def ssave (s0 : State) : List (BitVec 8) :=
  unpack64 (s0.regs.regs 29#5) ++ unpack64 (s0.regs.regs 30#5) ++ unpack64 (s0.regs.regs 19#5) ++
    unpack64 (s0.regs.regs 20#5) ++ unpack64 (s0.regs.regs 21#5) ++ unpack64 (s0.regs.regs 22#5) ++
    unpack64 (s0.regs.regs 23#5)

/-! ## The data of a run -/

/-- The fixed data of a run: the placement, the entry state, the buffers, and the input/output
mode unpacked (`J` is what `ioPre` holds besides the output buffer). -/
structure Run where
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  I : BitVec 64
  O : BitVec 64
  K : BitVec 64
  IV : BitVec 64
  io : Option Bool
  roK : Bool
  roV : Bool
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  ivb : List (BitVec 8)
  /-- the initial contents of the output buffer -/
  buf : List (BitVec 8)
  n : Nat
  J : SepProp
  R : SepProp
  hkey : KeySchedOkC key ks
  hxl : x.length = 16 * n
  hn1 : 1 ≤ n
  hn : n ≤ 2 ^ 32
  hivl : ivb.length = 16
  hbl : buf.length = x.length
  hIn : ∀ (m : Memory) (y : List (BitVec 8)) (G : SepProp), (m ⊨ (O ↦ₛ y) ∗ J ∗ G) →
    ∀ off, y.drop off = buf.drop off → Readable m (I + BitVec.ofNat 64 off) (x.drop off)
  hOut : ∀ (m : Memory) (y : List (BitVec 8)) (G : SepProp), (m ⊨ (O ↦ₛ y) ∗ J ∗ G) →
    m ⊨ ioPost io I O x y ∗ G
  /-- the key schedule and the read-only data lie in user space (from the contract's `within`) -/
  hW : ∀ h : Heap, (bytesIn roK K ks ∗ roData pl).holds h → UserSpace.HeapOk h
  /-- the contract's frame lies in user space -/
  hfr : UserSpace.Range (s0.sp - BitVec.ofNat 64 (frK key.length)) (frK key.length)
  hal : (s0.sp &&& 0b1111#64) = 0#64
  hrun : s0.status = .Running

namespace Run

variable (c : Run)

def nr : Nat := rounds c.key.length

def icb : BitVec 128 := blockOfBytes c.ivb

/-- The output buffer after `k` blocks. -/
def y (k : Nat) : List (BitVec 8) := out c.key c.icb c.x k ++ c.buf.drop (16 * k)

/-- The memory of the run: the output buffer after `k` blocks, `J`, the stack part `G`, and the
untouched rest (key schedule, IV, read-only data, caller frame). -/
def Mem (m : Memory) (k : Nat) (G : SepProp) : Prop :=
  m ⊨ (c.O ↦ₛ c.y k) ∗ c.J ∗ G ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
    roData c.pl ∗ c.R

/-- The bottom of the contract's frame. -/
def T : BitVec 64 := c.s0.sp - BitVec.ofNat 64 (frB c.nr)

/-- The round keys as loaded from the key schedule. -/
def C (i : Nat) : BitVec 128 := ksC c.ks i

/-- The counter of block `j` in `REV32` form (as the 8-block path keeps it). -/
def ctrv (j : Nat) : BitVec 128 := addTop (rv32 (vOfBytes c.ivb)) j

/-- The big-endian counter word of `icb` (what `ldr w23, [x4, #12]; rev w23, w23` loads). -/
def ctrw : BitVec 32 := c.icb.extractLsb' 0 32

/-- The callee-saved part of a final state: `x19 … x29` and `d8 … d15` those of entry. -/
def Kept (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : Prop :=
  (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → (v i).truncate 64 = (c.s0.vregs.regs i).truncate 64)

end Run

/-- What the caller's goal needs from a return: from any running state `sb`, the return to
`x30` with `sp` restored, the callee-saved registers kept, and all blocks written with the
whole frame given back. -/
def Fin (c : Run) (Q : State → Prop) : Prop :=
  ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128),
    sb.status = .Running → c.Mem m c.n (memRegion c.T (frB c.nr)) → c.Kept r v →
    Q (mkS sb (c.s0.regs.regs 30#5) r c.s0.sp ps m v)

/-! ## The 8-block path -/

/-- The stack part of the memory in the 8-block loop: the key area and the save area. -/
def bigStack (c : Run) : SepProp :=
  (c.T ↦ₛ kimgC c.nr c.C) ∗ ((c.s0.sp - 80#64) ↦ₛ bsave c.s0)

/-- The registers the 8-block loop keeps. -/
structure BigRegs (c : Run) (k : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = c.I + BitVec.ofNat 64 (16 * k)
  x1 : r 1#5 = c.O + BitVec.ofNat 64 (16 * k)
  x2 : r 2#5 = BitVec.ofNat 64 (c.n - k)
  x13 : r 13#5 = cst c.pl + 128#64
  x14 : r 14#5 = c.s0.sp - 80#64
  x15 : r 15#5 = BitVec.ofNat 64 c.nr
  high : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i

/-- At `0x1120` (sp = `T`), `k` blocks written, `k < n`. -/
structure BigInv (c : Run) (k : Nat) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128)
    (m : Memory) : Prop where
  hk : k < c.n
  regs : BigRegs c k r
  v0 : v 0#5 = c.ctrv k
  v11 : v 11#5 = lane 1
  v12 : v 12#5 = lane 2
  v13 : v 13#5 = lane 3
  v14 : v 14#5 = lane 4
  v15 : v 15#5 = c.ctrv k
  mem : c.Mem m k (bigStack c)

/-- At `0x1158` (sp = `T`), after `_bsaes_encrypt8_alt`: the encrypted counters `k … k+7` in
`outReg`. -/
structure BigMid (c : Run) (k : Nat) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128)
    (m : Memory) : Prop where
  hk : k < c.n
  regs : BigRegs c k r
  out : ∀ q, q < 8 →
    bytesOf (v (BitVec.ofNat 5 (outReg q))) = encrypt c.key (bytesOfBlock (incN (k + q) c.icb))
  v11 : v 11#5 = lane 1
  v12 : v 12#5 = lane 2
  v13 : v 13#5 = lane 3
  v14 : v 14#5 = lane 4
  v15 : v 15#5 = c.ctrv (k + 8)
  mem : c.Mem m k (bigStack c)

/-- At `0x124c` (sp = `T`), all blocks written. -/
structure BigExit (c : Run) (r : BitVec 5 → BitVec 64) (m : Memory) : Prop where
  x14 : r 14#5 = c.s0.sp - 80#64
  high : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i
  mem : c.Mem m c.n (bigStack c)

/-! ## The small path (blocks < 8) -/

/-- The stack part of the memory in the small loop: the save area `sv` (its first 56 bytes the
saved registers), the output block `ob` of the last `AES_encrypt`, the counter block `cb`, and
the rest of the contract frame below. -/
def smallStack (c : Run) (sv ob cb : List (BitVec 8)) : SepProp :=
  ((c.s0.sp - 96#64) ↦ₛ sv) ∗ ((c.s0.sp - 32#64) ↦ₛ ob) ∗ ((c.s0.sp - 16#64) ↦ₛ cb) ∗
    memRegion c.T (frB c.nr - 96)

/-- At `0x12a8` (sp = `sp₀ - 96`), `k` blocks written, `k < n`. -/
structure SInv (c : Run) (k : Nat) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128)
    (m : Memory) (sv ob : List (BitVec 8)) : Prop where
  hk : k < c.n
  x19 : r 19#5 = c.I + BitVec.ofNat 64 (16 * k)
  x20 : r 20#5 = c.O + BitVec.ofNat 64 (16 * k)
  x21 : r 21#5 = BitVec.ofNat 64 (c.n - k)
  x22 : r 22#5 = c.K
  x23 : r 23#5 = c.ctrw.zeroExtend 64 + BitVec.ofNat 64 k
  high : ∀ i : BitVec 5, 24 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i
  vhigh : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 →
    (v i).truncate 64 = (c.s0.vregs.regs i).truncate 64
  hsv : sv.length = 64 ∧ sv.take 56 = ssave c.s0
  hob : ob.length = 16
  mem : c.Mem m k (smallStack c sv ob (bytesOfBlock (incN k c.icb)))

/-- At `0x12dc` (sp = `sp₀ - 96`), all blocks written. -/
structure SExit (c : Run) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128)
    (m : Memory) (sv ob cb : List (BitVec 8)) : Prop where
  high : ∀ i : BitVec 5, 24 ≤ i.toNat → i.toNat < 30 → r i = c.s0.regs.regs i
  vhigh : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 →
    (v i).truncate 64 = (c.s0.vregs.regs i).truncate 64
  hsv : sv.length = 64 ∧ sv.take 56 = ssave c.s0
  hob : ob.length = 16
  hcb : cb.length = 16
  mem : c.Mem m c.n (smallStack c sv ob cb)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainMem
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: reads from the key area and from `_bsaes_consts` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

/-! ## Lists of uniform blocks -/

/-! ## `_bsaes_consts` -/

/-- The 192 bytes of `_bsaes_consts`. -/
def cbytes : List (BitVec 8) := opensslDebianAesGcmAllData[10].bytes

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE2
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: `_bsaes_key_convert` in separation logic

`kc_reach_pf`: the proved `KC.kc_reach` (as `KC.kc_reach_wb`, with the final memory the
`writeBlocks` of the run) restated with the key area owned at `x17`, the key schedule at `x9` and
the library's read-only data framed beside it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main.E2

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian

variable {cpu : V2.Cpu}

/-! ## Heaps -/

/-! ## Blocks of stores in separation logic -/

/-- The bytes of the blocks `f 0 … f (n-1)`. -/
def blocks (f : Nat → BitVec 128) (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap fun t => bytesOf (f t)

/-! ## Reads -/

/-! ## `_bsaes_key_convert` -/

end AesGcmDebianAll.Bs.Main.E2
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainCode
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the code (text offset 76192, 151 words) and fetches

Generated from the library's placed code (`opensslDebianAesGcmAllPlacedCode`). Word `k` is at
`Af pl (4 * k)`; word 133 (`0x12b4`) is the `bl AES_encrypt` with its `CALL26` relocation, the
only relocation of the function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

def words : List (BitVec 32) := [
  0xd503245f#32,
  0xf100205f#32,
  0x54000e83#32,
  0xa9bb7bfd#32,
  0x6d0127e8#32,
  0x6d022fea#32,
  0x6d0337ec#32,
  0x6d043fee#32,
  0xb940f06f#32,
  0x910003ee#32,
  0x910183f1#32,
  0xcb0f1e31#32,
  0xaa0303e9#32,
  0xaa0f03ea#32,
  0x9100023f#32,
  0x97fffef1#32,
  0x6e2f1ce7#32,
  0x3d800227#32,
  0x3dc00080#32,
  0x9100816d#32,
  0x3dc003e4#32,
  0x4f000428#32,
  0x4f00e409#32,
  0x6e20080f#32,
  0x6e200800#32,
  0x6e08212b#32,
  0x6e200884#32,
  0x4eab856c#32,
  0x3d8003e4#32,
  0x4eac856d#32,
  0x4eac858e#32,
  0x14000001#32,
  0x4eab85e1#32,
  0x910043e9#32,
  0x4eac85e2#32,
  0x3dc001a9#32,
  0x3dc003e8#32,
  0x4ead85e3#32,
  0xaa0f03ea#32,
  0xd10101ab#32,
  0x4eae8446#32,
  0x4eae85e4#32,
  0x4eae8467#32,
  0x4eae848f#32,
  0x4eae8425#32,
  0x97fffd53#32,
  0xf1002042#32,
  0x540003a3#32,
  0x3cc10410#32,
  0x3cc10411#32,
  0x6e311c21#32,
  0x3cc10411#32,
  0x6e301c00#32,
  0x6e311c84#32,
  0x3c810420#32,
  0x3cc10410#32,
  0x3c810421#32,
  0x4eaf1de0#32,
  0x3c810424#32,
  0x3cc10401#32,
  0x6e301cc4#32,
  0x6e211c61#32,
  0x3cc10403#32,
  0x6e231ce3#32,
  0x3cc10406#32,
  0x6e261c42#32,
  0x3cc10406#32,
  0x6e261ca5#32,
  0x3c810424#32,
  0x3c810421#32,
  0x3c810423#32,
  0x3c810422#32,
  0x3c810425#32,
  0x54fffae1#32,
  0x14000021#32,
  0xd503201f#32,
  0x91002042#32,
  0x3cc10410#32,
  0x6e301c00#32,
  0x3c810420#32,
  0xf100085f#32,
  0x54000343#32,
  0x3cc10411#32,
  0x6e311c21#32,
  0x3c810421#32,
  0x540002c0#32,
  0x3cc10412#32,
  0x6e321c84#32,
  0x3c810424#32,
  0xf100105f#32,
  0x54000223#32,
  0x3cc10413#32,
  0x6e331cc6#32,
  0x3c810426#32,
  0x540001a0#32,
  0x3cc10414#32,
  0x6e341c63#32,
  0x3c810423#32,
  0xf100185f#32,
  0x54000103#32,
  0x3cc10415#32,
  0x6e351ce7#32,
  0x3c810427#32,
  0x54000080#32,
  0x3dc00016#32,
  0x6e361c42#32,
  0x3c810422#32,
  0x4f00e400#32,
  0x4f00e401#32,
  0xac8107e0#32,
  0xeb2e63ff#32,
  0x54ffffc1#32,
  0x6d4127e8#32,
  0x6d422fea#32,
  0x6d4337ec#32,
  0x6d443fee#32,
  0xa8c57bfd#32,
  0xd65f03c0#32,
  0xa9ba7bfd#32,
  0xa90153f3#32,
  0xa9025bf5#32,
  0xf9001bf7#32,
  0xaa0003f3#32,
  0xaa0103f4#32,
  0xaa0203f5#32,
  0xaa0303f6#32,
  0xb9400c97#32,
  0x3dc00081#32,
  0x5ac00af7#32,
  0x3d8017e1#32,
  0x910143e0#32,
  0x910103e1#32,
  0xaa1603e2#32,
  0x94000000#32,
  0x3cc10660#32,
  0x3dc013e1#32,
  0x910006f7#32,
  0x5ac00ae0#32,
  0xb9005fe0#32,
  0x6e211c00#32,
  0x3c810680#32,
  0xf10006b5#32,
  0x54fffe81#32,
  0x4f00e400#32,
  0x4f00e401#32,
  0xad0207e0#32,
  0xf9401bf7#32,
  0xa9425bf5#32,
  0xa94153f3#32,
  0xa8c67bfd#32,
  0xd65f03c0#32]

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE3
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: step lemmas for the 8-block entry, setup and loop head

`ADD Vd.4S`, `MOVI Vd.4S, #1`, `MOV sp, Xn`, `SUB Xd, Xn, Xm, LSL #k`, `LDR Wt, [Xn, #off]`,
`LDR/STR Qt, [sp, #off]`, and the lane arithmetic of the counters (`addTop`, `lane`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main.E

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
def add4s (a b : BitVec 128) : BitVec 128 := zipSimdLanes true 32 a b (fun x y => x + y)

/-! ## Lanes -/

end AesGcmDebianAll.Bs.Main.E
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE6
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block entry (`0x10a0`-`0x10dc`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

namespace E

/-- 64-bit stores of the words `ws` at `a + 8 i`, `a + 8 (i + 1)`, …. -/
def wseq (m : Memory) (a : BitVec 64) (i : Nat) : List (BitVec 64) → Memory
  | [] => m
  | w :: ws => wseq (m.write64 (a + BitVec.ofNat 64 (8 * i)) w) a (i + 1) ws

end E

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainMath
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the math stubs of the Blueprint -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

/-! ## `REV32` -/

/-! ## The model keeps `v11`-`v15` -/

def far (ops : List VOp) : Bool := ops.all fun op => decide (op.dst < 11 ∨ 15 < op.dst)

/-! ## The C key schedule -/

/-! ## Counters -/

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Gcm128.B_Within
/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

end AesGcmAll128.B
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS3
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: `AES_encrypt`'s precondition at the small loop's call -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D
open AesGcmAll128.B (Bnd )

/-- The registers at the call of `AES_encrypt` (`0x12b4`), as in the Blueprint. -/
def sprep' (c : Run) (r : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd r 0#5 (c.s0.sp - 16#64)) 1#5
    (c.s0.sp - 32#64)) 2#5 c.K) 30#5 (Af c.pl 536)

/-- The caller's frame during `AES_encrypt`, as in the Blueprint. -/
def sframe' (c : Run) (k : Nat) (sv : List (BitVec 8)) : SepProp :=
  (c.O ↦ₛ c.y k) ∗ c.J ∗ ((c.s0.sp - 96#64) ↦ₛ sv) ∗ memRegion c.T (frB c.nr - 176) ∗
    bytesIn c.roV c.IV c.ivb ∗ c.R

/-- The ghost of the `AES_encrypt` call of block `k`, as in the Blueprint. -/
def gAes' (c : Run) (k : Nat) (ob : List (BitVec 8)) :
    Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  (some false, c.roK, c.key, c.ks, bytesOfBlock (incN k c.icb), ob)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainT1
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block store (`0x1158`-`0x1248`), step lemmas

`SP c k r0 i j r m`: in the store phase after the `k`-th pass, `j` input blocks loaded and `i`
output blocks stored (`i ≤ j`); `x0`, `x1` the input and output pointers, every other general
register as in `r0`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-- The store-phase facts. -/
structure SP (c : Run) (k : Nat) (r0 : BitVec 5 → BitVec 64) (i j : Nat)
    (r : BitVec 5 → BitVec 64) (m : Memory) : Prop where
  x0 : r 0#5 = c.I + BitVec.ofNat 64 (16 * (k + j))
  x1 : r 1#5 = c.O + BitVec.ofNat 64 (16 * (k + i))
  same : ∀ g : BitVec 5, g ≠ 0#5 → g ≠ 1#5 → r g = r0 g
  ij : i ≤ j
  mem : c.Mem m (k + i) (bigStack c)

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.ProvInit.Frozen
set_option autoImplicit false
namespace AesGcmAllInitFrozen
open Arm64


/-- Keeping the cells of every read-execute byte. -/
def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AesGcmAllInitFrozen
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainBP
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the Blueprint

The contract `publicOk_ossl_bsaes_ctr32_encrypt_blocks` (as `ctr32_ok`) assembled from the
machine segments (stubs), `_bsaes_key_convert` (`kc_reach_stub`, stand-in for `KC.kc_reach`),
the proved `_bsaes_encrypt8_alt` (`E8.e8_reach`) and its model's correctness (`e8run_correct`),
and the proved contract of `AES_encrypt` (`publicOk_AES_encrypt`) through `call_internal`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-- The entry registers `x0`-`x4`. -/
def EntryRegs (c : Run) (r : BitVec 5 → BitVec 64) : Prop :=
  r 0#5 = c.I ∧ r 1#5 = c.O ∧ r 2#5 = BitVec.ofNat 64 c.n ∧ r 3#5 = c.K ∧ r 4#5 = c.IV

/-- Text-block offset of `AES_encrypt`. -/
abbrev AESoff : Nat := 70080

/-- The registers at the call of `AES_encrypt` (`0x12b4`). -/
def sprep (c : Run) (r : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd r 0#5 (c.s0.sp - 16#64)) 1#5
    (c.s0.sp - 32#64)) 2#5 c.K) 30#5 (Af c.pl 536)

/-- The caller's frame during `AES_encrypt`. -/
def sframe (c : Run) (k : Nat) (sv : List (BitVec 8)) : SepProp :=
  (c.O ↦ₛ c.y k) ∗ c.J ∗ ((c.s0.sp - 96#64) ↦ₛ sv) ∗ memRegion c.T (frB c.nr - 176) ∗
    bytesIn c.roV c.IV c.ivb ∗ c.R

/-- The ghost of the `AES_encrypt` call of block `k`. -/
def gAes (c : Run) (k : Nat) (ob : List (BitVec 8)) :
    Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) :=
  (some false, c.roK, c.key, c.ks, bytesOfBlock (incN k c.icb), ob)

/-! ## Stubs -/

/-! ## Assembly -/

end AesGcmDebianAll.Bs.Main
end



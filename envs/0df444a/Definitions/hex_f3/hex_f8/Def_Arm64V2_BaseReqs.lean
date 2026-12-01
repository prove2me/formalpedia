-- Prove2me | Definitions.hex_f3.hex_f8.Def_Arm64V2_BaseReqs
-- name    : Arm64V2_BaseReqs
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:13:59.854303+00:00
-- url     : https://prove2.me/theorems/f3f844ad-59a4-59b1-ae30-2b34d1c2d956
-- title:
--   Arm64 semantics v2 — Arm64.V2.baseReqs: the capability bits v1's instructions need
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_BaseReqs.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_BaseReqs.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_BaseReqs.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_34.hex_c5.Def_Arm64V2_Cpu

/-!
# `Arm64.V2.baseReqs`: the capability bits v1's instructions need

Audited 2026-11-30 (`V2Tests/BaseReqsAudit.lean`, `v2-work/baseReqs-audit/`). Every change from the
first cut is marked `AUDIT:` with the oracle evidence.

Audit oracles, run on 709,926 distinct words v1's `Arm64.decode` accepts (351,309 from the
Debian corpus `coverage/work/words.tsv`, the rest generated over every decoder class):
- LLVM 21 `llvm-objdump`: each word disassembled with every A64 feature on, then with each feature
  removed (118 runs); a word that stops disassembling needs that feature.
- QEMU 10.2.4 `qemu-aarch64` on 13 CPU models (cortex-a35/a53/a55/a57/a72/a76/a710/a78ae,
  neoverse-n1/n2/v1, a64fx, max): 466,283 non-branch words executed once each; a word that raised
  `SIGILL` on a CPU whose `AT_HWCAP`/`AT_HWCAP2` satisfies its requirements is under-gated.

Result: **no word that v1's evaluator executes is under-gated** by the original table (both
oracles). Every change below concerns words v1 *decodes* but its evaluator ends with
`.Exception "unsupported …"` today, so none changes a v2 run. They matter the moment v1's
evaluator (or a v2 override of it) learns those encodings: the table would then let them run on
CPUs where they trap.

The table errs towards requiring more: every instruction that touches the SIMD&FP registers,
`FPCR` or `FPSR` requires both `HWCAP_FP` and `HWCAP_ASIMD`. (The architecture implements the two
together: `ID_AA64PFR0_EL1.AdvSIMD` must equal `.FP` apart from the half-precision level.)
Requiring too much only makes v2 fault where the machine would not, which never makes a proved
statement false. Requiring too little would.

Instructions in the hint space (`BTI`, `PACIASP`, ...) execute as `NOP` on every CPU and need nothing.
-/

@[expose] public section

namespace Arm64.V2

open Hwcap

/-- `HWCAP_FP` and `HWCAP_ASIMD`. -/
def fpsimd : List HwcapBit := [FP, ASIMD]

/-- Half-precision scalar arithmetic needs `HWCAP_FPHP` on top of `fpsimd`. Conversions between
half precision and other formats (`FCVT`, `FMOV` of an `H` register) need only `fpsimd`; v1
decodes them in the same classes, so they are carved out by opcode below. -/
def fpType (ftype : BitVec 2) (halfBase : Bool) : List HwcapBit :=
  if ftype = 3#2 && !halfBase then fpsimd ++ [FPHP] else fpsimd

/-- Half-precision Advanced SIMD (vector FP16) needs `HWCAP_ASIMDHP`; `FPHP` is added too (the
architecture implements them together, so this costs nothing). -/
def simdHalf : List HwcapBit := fpsimd ++ [FPHP, ASIMDHP]

/-- AUDIT: `FMOV`/`FCVT*`/`SCVTF`/`UCVTF` (general register) encodings with `rmode != 00` other
than the base ones (`FCVT{N,P,M,Z}{S,U}` with opcode `00x`, `FMOV Vd.D[1]` with
`rmode:opcode = 01:11x`, `FJCVTZS` with `11:110`) are FEAT_FPRCVT (or unallocated).
LLVM: 108 words (`fcvtas s3, d1` = `1e7a0023`, `scvtf d1, s2` = `1e7c0041`, `fcvtzs s16, d1` =
`1e760030`, ...) disassemble only with `+fprcvt`; QEMU raises `SIGILL` for all of them on all
13 CPU models (QEMU 10.2 does not implement FEAT_FPRCVT). Original table: `fpsimd` only. -/
def isFprcvt (rmode : BitVec 2) (opcode : BitVec 3) : Bool :=
  rmode != 0#2 && opcode.toNat ≥ 2 && !(rmode == 1#2 && opcode.toNat ≥ 6) &&
    !(rmode == 3#2 && opcode == 6#3)

/-- Capability bits needed by a v1 instruction. -/
def baseReqs : Arm64.Instr → List HwcapBit
  -- Base integer instructions that need an optional feature.
  -- Both oracles agree: `crc32*` needs LLVM `crc`; `cas*`/`casp*`/`ld<op>*`/`st<op>*`/`swp*` need
  -- `lse`; `ldapr*` needs `rcpc`; `ldapur*`/`stlur*` need `rcpc-immo`. On QEMU each runs exactly
  -- on the CPU models reporting `CRC32`/`ATOMICS`/`LRCPC`/`ILRCPC`.
  | .crc32 .. => [CRC32]
  | .cas .. | .casp .. | .atomicRmw .. => [ATOMICS]
  | .ldapr .. => [LRCPC]
  | .ldapurStlur .. => [ILRCPC]
  -- `SB` is `DSB`-space CRm = 0, op2 = 7. (AUDIT: v1 never decodes op2 = 7, nor `DSB nXS`
  -- (op2 = 1), so this branch is unreachable; kept for safety. `SSBB` (CRm = 0, op2 = 4),
  -- `PSSBB` (CRm = 4, op2 = 4) and `DMB #0` are base: no LLVM feature, run on every QEMU model.)
  | .barrier crm op2 => if crm = 0#4 && op2 = 7#3 then [SB] else []
  -- System registers: `FPCR`/`FPSR` need floating point. AUDIT: the only registers v1 executes
  -- are `NZCV`, `FPCR`, `FPSR`, `TPIDR_EL0` and `DCZID_EL0` (all others end the run); none needs an
  -- optional feature. LLVM does not gate `FPCR`/`FPSR` (it only renames them without
  -- `fp-armv8`); the Arm ARM makes them UNDEFINED without FP, so the gate stays (over-gating).
  -- `MIDR_EL1` is gated on `CPUID` in `execBase`, not here.
  | .sysReg _ sysreg _ => if sysreg = 0x5a20#15 || sysreg = 0x5a21#15 then fpsimd else []
  -- SIMD&FP loads and stores, moves and arithmetic.
  | .ldrSimd .. | .strSimd .. | .ldrSimdLit .. | .ldpSimd .. | .stpSimd .. | .ldnpSimd ..
  | .stnpSimd .. | .st1SinglePost .. | .simdLdSt1Single .. | .simdLdSt1Multi ..
  | .simdLdStMulti .. | .simdLd1r .. => fpsimd
  -- `FMOV` general <-> SIMD&FP: the `H` forms (ftype = 3) need FEAT_FP16.
  | .fmovGprVec sf ftype rmode opcode _ _ =>
    -- AUDIT: `FJCVTZS Wd, Dn` (sf = 0, ftype = 01, rmode = 11, opcode = 110) is FEAT_JSCVT.
    -- LLVM: `1e7e0041 fjcvtzs w1, d2` needs `jsconv`; QEMU: `SIGILL` on a35/a53/a55/a57/a72/
    -- a76/a78ae/n1/a64fx (no `HWCAP_JSCVT`), runs on a710/n2/v1/max. Original: `fpsimd` only.
    if !sf && ftype = 1#2 && rmode = 3#2 && opcode = 6#3 then fpsimd ++ [JSCVT]
    else if isFprcvt rmode opcode then fpType ftype false ++ [FPRCVT]
    else fpType ftype false
  -- `FCVT` (opcode 0001xx) between precisions is base FP even with a half-precision operand.
  | .fpDataProc1 ftype opcode _ _ =>
    -- AUDIT: opcode 000110 with ftype = 01 is `BFCVT Hd, Sn` (FEAT_BF16), not `FCVT`. LLVM:
    -- `1e634041 bfcvt h1, s2` needs `bf16`; QEMU: `SIGILL` on every model without `HWCAP2_BF16`.
    -- Original: `fpsimd` only (it fell in the 0001xx `FCVT` carve-out).
    if opcode = 6#6 then fpsimd ++ [BF16]
    -- AUDIT: opcodes 0100xx (ftype 0x) are `FRINT32Z/32X/64Z/64X` (FEAT_FRINTTS). LLVM:
    -- `1e284041 frint32z s1, s2`, `1e29c041 frint64x s1, s2` need `fptoint`; QEMU: `SIGILL` on
    -- every model without `HWCAP2_FRINT`. Original: `fpsimd` only.
    else if opcode.extractLsb' 2 4 = 4#4 then fpType ftype false ++ [FRINT]
    else fpType ftype (opcode.extractLsb' 2 4 = 1#4)
  | .fpDataProc2 ftype .. | .fpCompare ftype .. | .fpImm ftype .. | .fpCondCompare ftype ..
  | .fpCondSelect ftype .. | .fpDataProc3 ftype .. | .fpFixedConv _ ftype .. => fpType ftype false
  | .simdImmShift _ op immh _ opcode _ _ =>
    -- AUDIT: `FMOV Vd.4H/8H, #imm` (modified immediate, op = 0, cmode = 1111, o2 = 1) and the
    -- fixed-point `SCVTF`/`UCVTF` (opcode 11100) / `FCVTZS`/`FCVTZU` (opcode 11111) with
    -- `immh = 001x` (16-bit lanes) are FEAT_FP16. LLVM: `0f03fc41 fmov v1.4h, #0.5625`,
    -- `0f11e6a9 scvtf v9.4h, v21.4h, #15`, `0f14fccd fcvtzs v13.4h, v6.4h, #12` need `fullfp16`;
    -- QEMU: `SIGILL` on a35/a53/a57/a72 (no `ASIMDHP`). Original: `fpsimd` only.
    if (immh = 0#4 && !op && opcode = 31#5) ||
        ((immh = 2#4 || immh = 3#4) && (opcode = 28#5 || opcode = 31#5)) then simdHalf
    else fpsimd
  | .simdThreeSame _ u size _ opcode _ _ =>
    -- AUDIT: `FMLAL`/`FMLSL` (U = 0, opcode 11101) and `FMLAL2`/`FMLSL2` (U = 1, opcode 11001),
    -- size 00 (`FMLAL`) or 10 (`FMLSL`), are FEAT_FHM. LLVM: `0e23ec41 fmlal v1.2s, v2.2h, v3.2h`,
    -- `2e23cc41 fmlal2 ...` need `fp16fml`; QEMU: `SIGILL` on every model without `ASIMDFHM`.
    -- Original: `fpsimd` only.
    if size.extractLsb' 0 1 = 0#1 &&
        ((!u && opcode = 29#5) || (u && opcode = 25#5)) then simdHalf ++ [ASIMDFHM]
    -- AUDIT: size 1x, opcode 11011 is `FAMAX` (U = 0) / `FAMIN` (U = 1) (FEAT_FAMINMAX; LLVM
    -- `0ea3dc41 famax v1.2s, v2.2s, v3.2s` needs `faminmax`); size 1x, U = 1, opcode 11111 is
    -- `FSCALE` (FEAT_FP8; LLVM `2ea3fc41 fscale` needs `fp8`). QEMU implements neither (`SIGILL`
    -- on all 13 models). Original: `fpsimd` only.
    else if size.extractLsb' 1 1 = 1#1 && opcode = 27#5 then fpsimd ++ [FAMINMAX]
    else if size.extractLsb' 1 1 = 1#1 && u && opcode = 31#5 then fpsimd ++ [F8CVT]
    else fpsimd
  | .simdTwoRegMisc _ u size opcode _ _ =>
    -- AUDIT: size 0x, opcode 1111x is `FRINT32Z/64Z` (U = 0) / `FRINT32X/64X` (U = 1), FEAT_FRINTTS.
    -- LLVM: `0e21e841 frint32z v1.2s, v2.2s` needs `fptoint`; QEMU: `SIGILL` without
    -- `HWCAP2_FRINT`. Original: `fpsimd` only.
    if size.extractLsb' 1 1 = 0#1 && opcode.extractLsb' 1 4 = 15#4 then fpsimd ++ [FRINT]
    -- AUDIT: U = 0, size 10, opcode 10110 is `BFCVTN{2}` (FEAT_BF16). LLVM: `0ea16841 bfcvtn
    -- v1.4h, v2.4s` needs `bf16`; QEMU: `SIGILL` without `HWCAP2_BF16`. Original: `fpsimd` only.
    else if !u && size = 2#2 && opcode = 22#5 then fpsimd ++ [BF16]
    -- AUDIT: U = 1, opcode 10111 is `F1CVTL/F2CVTL/BF1CVTL/BF2CVTL{2}` (FEAT_FP8). LLVM:
    -- `2e217841 f1cvtl v1.8h, v2.8b` needs `fp8`; QEMU implements none (`SIGILL` everywhere).
    -- Original: `fpsimd` only.
    else if u && opcode = 23#5 then fpsimd ++ [F8CVT]
    else fpsimd
  | .simdAcrossLanes _ u size opcode _ _ =>
    -- AUDIT: U = 0 with size 00/10 and opcode 01100 (`FMAXNMV`/`FMINNMV`) or 01111
    -- (`FMAXV`/`FMINV`) is the half-precision form (FEAT_FP16). LLVM: `0e30c85a fmaxnmv h26,
    -- v2.4h`, `0eb0f87c fminv h28, v3.4h` need `fullfp16`; QEMU: `SIGILL` on a35/a53/a57/a72
    -- (no `ASIMDHP`). Original: `fpsimd` only.
    if !u && size.extractLsb' 0 1 = 0#1 && (opcode = 12#5 || opcode = 15#5) then simdHalf
    else fpsimd
  | .simdInsDup .. | .simdPermute .. | .simdExt .. | .simdTbl .. | .simdAddpScalar ..
  | .simdDupScalar .. | .simdThreeDiff .. => fpsimd
  -- `PMULL`/`PMULL2` on 64-bit lanes is FEAT_PMULL; on 8-bit lanes it is base Advanced SIMD.
  -- (AUDIT: confirmed. LLVM: `0e20e000 pmull v0.8h, v0.8b, v0.8b` needs only `neon`;
  -- `4ee0e000 pmull2 v0.1q, v0.2d, v0.2d` needs `aes`, which is Linux `PMULL` for this mnemonic.)
  | .simdPmull _ is64 _ _ _ => if is64 then fpsimd ++ [PMULL] else fpsimd
  -- Cryptographic extensions. (AUDIT: all confirmed by LLVM, split by mnemonic since LLVM's
  -- `sha2` covers SHA1 and SHA256 and its `sha3` covers SHA512 and SHA3.)
  | .aes .. => fpsimd ++ [AES]
  -- Two-register SHA: `SHA1H`, `SHA1SU1` (SHA1); `SHA256SU0` (SHA2).
  | .cryptoSha2Reg opcode _ _ => if opcode = 2#5 then fpsimd ++ [SHA2] else fpsimd ++ [SHA1]
  -- Three-register SHA: opcodes 0-3 `SHA1C/P/M/SU0` (SHA1); 4-6 `SHA256H/H2/SU1` (SHA2).
  | .cryptoSha3Reg opcode _ _ _ => if opcode.toNat < 4 then fpsimd ++ [SHA1] else fpsimd ++ [SHA2]
  | .cryptoSha512Reg2 .. => fpsimd ++ [SHA512]
  -- `SHA512H/H2/SU1` (SHA512); opcode 3 is `RAX1` (SHA3).
  | .cryptoSha512Reg3 opcode _ _ _ => if opcode = 3#2 then fpsimd ++ [SHA3] else fpsimd ++ [SHA512]
  | .cryptoSha3FourReg .. | .cryptoXar .. => fpsimd ++ [SHA3]
  | _ => []

end Arm64.V2



-- Prove2me | Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
-- name    : AesGcmDebianAll_Cpu
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T00:01:21.429002+00:00
-- url     : https://prove2.me/theorems/436e9160-c4bb-50e4-999b-b0f4b8ad6e6f
-- title:
--   The CPU and OpenSSL's AArch64 capability word
-- statement:
--   Definitions about an `Arm64.V2.Cpu` (bundle [`Arm64V2_Cpu`](https://prove2.me/theorems/34c50680-d319-52bf-b80f-0c9c0418a923): `AT_HWCAP`, `AT_HWCAP2` and the emulated `MIDR_EL1`) and OpenSSL's 32-bit capability word `OPENSSL_armcap_P`, whose bits `crypto/arm_arch.h` names (0 `ARMV7_NEON`, 2 `ARMV8_AES`, 5 `ARMV8_PMULL`, 7 `ARMV8_CPUID`, 11 `ARMV8_SHA3`, 12 `ARMV8_UNROLL8_EOR3`, 15 `ARMV8_HAVE_SHA3_AND_WORTH_USING`, 16 `ARMV8_UNROLL12_EOR3`, and others).
--   - `BaseCpu cpu`: `cpu` reports `HWCAP_FP` and `HWCAP_ASIMD`. `ReqAes`, `ReqPmull`, `ReqAesSha3`, `ReqAesPmull`, `ReqAesPmullSha3`: `BaseCpu` and the named extensions, the requirements of the code's functions.
--   - `CapSound cpu cap`: the bits the AES-GCM code reads claim only what `cpu` has: bit 0 FP and Advanced SIMD, bit 2 AES, bit 5 PMULL, bits 12 and 16 SHA3 (the code they select uses `EOR3`).
--   - `capHw cpu`, `midrOf cpu`, `capModel m c`, `capOf cpu`, `rsaOf cpu`: what `OPENSSL_cpuid_setup` computes when `OPENSSL_armcap` is unset, transcribed from `crypto/armcap.c` (the `OSSL_IMPLEMENT_GETAUXVAL` branch Debian compiles, lines 309–352 and 404–446). `isModel m imp part` is `MIDR_IS_CPU_MODEL` and `implementer m` is `MIDR_IMPLEMENTER` of `crypto/arm_arch.h` (lines 124–146), which reads `MIDR_EL1` as `[31:24] implementer`, `[19:16] architecture`, `[15:4] part number`.
--
--   **Checked by execution.** `OPENSSL_cpuid_setup`, run on the semantics for eleven CPU descriptions (Neoverse V1, V2, N1, N2, Cobalt 100, AmpereOne, Cortex-A76, A72 and A53, Apple M1, a V1 without `HWCAP_CPUID`), writes exactly `capOf`, `midrOf` and `rsaOf` of each.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/armcap.c lines 112–146 and 248–446 (OPENSSL_cpuid_setup, the getauxval branch) and crypto/arm_arch.h lines 60–150

import Definitions.hex_34.hex_c5.Def_Arm64V2_Cpu

/-!
# The CPU and OpenSSL's AArch64 capability word

`OPENSSL_cpuid_setup` (`crypto/armcap.c` of OpenSSL 3.5.9, the `OSSL_IMPLEMENT_GETAUXVAL` branch
Debian's build compiles) sets OpenSSL's capability word from the Linux auxiliary vector and, when
`HWCAP_CPUID` is reported, from `MIDR_EL1`. The CPU is an `Arm64.V2.Cpu` (bundle `Arm64V2_Cpu`):
`AT_HWCAP`, `AT_HWCAP2` and the value an EL0 read of `MIDR_EL1` returns.
-/

namespace AesGcmDebianAll

open Arm64

/-! ## The CPU and OpenSSL's capability word

`OPENSSL_armcap_P` (`crypto/armcap.c`, a 32-bit data object of the library) holds OpenSSL's
capability bits (`crypto/arm_arch.h`): 0 `ARMV7_NEON`, 2 `ARMV8_AES`, 3 `ARMV8_SHA1`,
4 `ARMV8_SHA256`, 5 `ARMV8_PMULL`, 6 `ARMV8_SHA512`, 7 `ARMV8_CPUID`, 8 `ARMV8_RNG`, 9 `ARMV8_SM3`,
10 `ARMV8_SM4`, 11 `ARMV8_SHA3`, 12 `ARMV8_UNROLL8_EOR3`, 13 `ARMV8_SVE`, 14 `ARMV8_SVE2`,
15 `ARMV8_HAVE_SHA3_AND_WORTH_USING`, 16 `ARMV8_UNROLL12_EOR3`. -/

/-- `cpu` reports floating point and Advanced SIMD (`HWCAP_FP`, `HWCAP_ASIMD`). -/
def BaseCpu (cpu : V2.Cpu) : Prop :=
  cpu.has V2.Hwcap.FP = true ∧ cpu.has V2.Hwcap.ASIMD = true

/-- `cpu` reports FP, Advanced SIMD and AES. -/
def ReqAes (cpu : V2.Cpu) : Prop := BaseCpu cpu ∧ cpu.has V2.Hwcap.AES = true

/-- `cpu` reports FP, Advanced SIMD and PMULL. -/
def ReqPmull (cpu : V2.Cpu) : Prop := BaseCpu cpu ∧ cpu.has V2.Hwcap.PMULL = true

/-- `cpu` reports FP, Advanced SIMD, AES and SHA3. -/
def ReqAesSha3 (cpu : V2.Cpu) : Prop := ReqAes cpu ∧ cpu.has V2.Hwcap.SHA3 = true

/-- `cpu` reports FP, Advanced SIMD, AES and PMULL. -/
def ReqAesPmull (cpu : V2.Cpu) : Prop := ReqAes cpu ∧ cpu.has V2.Hwcap.PMULL = true

/-- `cpu` reports FP, Advanced SIMD, AES, PMULL and SHA3. -/
def ReqAesPmullSha3 (cpu : V2.Cpu) : Prop := ReqAesPmull cpu ∧ cpu.has V2.Hwcap.SHA3 = true

/-- The capability word `cap` claims only features `cpu` has, for the bits the AES-GCM code reads:
bit 0 (`ARMV7_NEON`) needs FP and Advanced SIMD, bit 2 (`ARMV8_AES`) `HWCAP_AES`, bit 5
(`ARMV8_PMULL`) `HWCAP_PMULL`, and bits 12 and 16 (`ARMV8_UNROLL8_EOR3`, `ARMV8_UNROLL12_EOR3`,
which select code using `EOR3`) `HWCAP_SHA3`. -/
def CapSound (cpu : V2.Cpu) (cap : BitVec 32) : Prop :=
  (cap.getLsbD 0 = true → BaseCpu cpu) ∧
  (cap.getLsbD 2 = true → cpu.has V2.Hwcap.AES = true) ∧
  (cap.getLsbD 5 = true → cpu.has V2.Hwcap.PMULL = true) ∧
  (cap.getLsbD 12 = true → cpu.has V2.Hwcap.SHA3 = true) ∧
  (cap.getLsbD 16 = true → cpu.has V2.Hwcap.SHA3 = true)

/-- `1 <<< i` when `c`, else `0`. -/
def bitIf (c : Bool) (i : Nat) : BitVec 32 :=
  if c then 1#32 <<< i else 0#32

/-- The capability bits `OPENSSL_cpuid_setup` derives from `AT_HWCAP` and `AT_HWCAP2`
(`crypto/armcap.c`, the `OSSL_IMPLEMENT_GETAUXVAL` branch): when `HWCAP_ASIMD` (bit 1) is set,
bit 0 and the bits of `HWCAP_AES` (3 → 2), `HWCAP_PMULL` (4 → 5), `HWCAP_SHA1` (5 → 3),
`HWCAP_SHA2` (6 → 4), `HWCAP_SM4` (19 → 10), `HWCAP_SHA512` (21 → 6), `HWCAP_CPUID` (11 → 7),
`HWCAP_SM3` (18 → 9), `HWCAP_SHA3` (17 → 11); in any case `HWCAP_SVE` (22 → 13), `HWCAP2_SVE2`
(1 → 14) and `HWCAP2_RNG` (16 → 8). -/
def capHw (cpu : V2.Cpu) : BitVec 32 :=
  let h (i : Nat) : Bool := cpu.hwcap.getLsbD i
  let h2 (i : Nat) : Bool := cpu.hwcap2.getLsbD i
  (if h 1 then
    bitIf true 0 ||| bitIf (h 3) 2 ||| bitIf (h 4) 5 ||| bitIf (h 5) 3 ||| bitIf (h 6) 4 |||
      bitIf (h 19) 10 ||| bitIf (h 21) 6 ||| bitIf (h 11) 7 ||| bitIf (h 18) 9 ||| bitIf (h 17) 11
  else 0#32) ||| bitIf (h 22) 13 ||| bitIf (h2 1) 14 ||| bitIf (h2 16) 8

/-- The value `OPENSSL_cpuid_setup` stores in the 32-bit `OPENSSL_arm_midr`: the low 32 bits of
`MIDR_EL1` when `capHw cpu` has `ARMV8_CPUID` (bit 7), else `0`. -/
def midrOf (cpu : V2.Cpu) : BitVec 32 :=
  if (capHw cpu).getLsbD 7 then cpu.midr.truncate 32 else 0#32

/-- `MIDR_IS_CPU_MODEL(m, imp, part)` (`crypto/arm_arch.h`): implementer, architecture `0xf` and
part number of `m` are `imp`, `0xf` and `part`. -/
def isModel (m : BitVec 32) (imp part : Nat) : Bool :=
  m &&& 0xff0ffff0#32 == BitVec.ofNat 32 (imp * 2 ^ 24 + 0xf * 2 ^ 16 + part * 16)

/-- `MIDR_IMPLEMENTER(m)`. -/
def implementer (m : BitVec 32) : Nat := (m >>> 24).toNat % 256

/-- The model-dependent capability bits of `OPENSSL_cpuid_setup`, for `MIDR` value `m` and the
capability bits `c` so far: when `c` has `ARMV8_SHA3` (bit 11), bit 12 for Neoverse V1, N2, V2
(implementer `0x41`, parts `0xd40`, `0xd49`, `0xd4f`), Microsoft Cobalt 100 (`0x6d`, `0xd49`) and every
Ampere part (implementer `0xc0`); bit 16 for V1, V2 and Ampere; bit 15 for the Apple M1 and M2 parts
(implementer `0x61`, parts `0x022`–`0x025`, `0x028`, `0x029`, `0x032`–`0x035`, `0x038`, `0x039`). -/
def capModel (m c : BitVec 32) : BitVec 32 :=
  let sha3 := c.getLsbD 11
  let ampere := implementer m == 0xc0
  let u8 := isModel m 0x41 0xd40 || isModel m 0x41 0xd49 || isModel m 0x6d 0xd49 ||
    isModel m 0x41 0xd4f || ampere
  let u12 := isModel m 0x41 0xd40 || isModel m 0x41 0xd4f || ampere
  let apple := [0x022, 0x023, 0x024, 0x025, 0x028, 0x029, 0x032, 0x033, 0x034, 0x035, 0x038, 0x039].any
    (isModel m 0x61 ·)
  bitIf (sha3 && u8) 12 ||| bitIf (sha3 && u12) 16 ||| bitIf (sha3 && apple) 15

/-- The capability word `OPENSSL_cpuid_setup` computes on `cpu` when `OPENSSL_armcap` is not set. -/
def capOf (cpu : V2.Cpu) : BitVec 32 :=
  capHw cpu ||| capModel (midrOf cpu) (capHw cpu)

/-- The value `OPENSSL_cpuid_setup` stores in `OPENSSL_armv8_rsa_neonized` when `OPENSSL_armcap` is
not set: `1` when `capHw cpu` has `ARMV7_NEON` and the `MIDR` value is a Cortex-A72 or a Neoverse N1
(implementer `0x41`, parts `0xd08`, `0xd0c`), else `0`. -/
def rsaOf (cpu : V2.Cpu) : BitVec 32 :=
  if (capHw cpu).getLsbD 0 && (isModel (midrOf cpu) 0x41 0xd08 || isModel (midrOf cpu) 0x41 0xd0c)
  then 1#32 else 0#32

end AesGcmDebianAll



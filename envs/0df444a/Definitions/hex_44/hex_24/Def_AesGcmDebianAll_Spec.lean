-- Prove2me | Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
-- name    : AesGcmDebianAll_Spec
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T00:03:36.633802+00:00
-- url     : https://prove2.me/theorems/44242218-cfb3-5f66-b7a3-30026cee3cd1
-- title:
--   Contracts of Debian OpenSSL's AArch64 AES-GCM on every CPU
-- statement:
--   The judgments, hypotheses and contracts of the mission, on the semantics with CPU features (`Arm64.V2.Step Arm64.V2.isa cpu`).
--   - **Judgments.** `internalOk f spec`: `f` is a symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and every hook table with `EnvOk`, `Arm64.V2.subroutine_ok Arm64.V2.isa cpu` holds at `f`'s address for `spec cpu pl` with the read-only data objects lent (`withData`, `roData`) and `UserSpace.Spec.within`. `publicOk` adds that `f` is exported. `onCpu req spec` adds the CPU condition `req cpu` to a contract's precondition.
--   - **Hypotheses.** `EnvOk pl externs`: `Placeable`, every GOT access relaxed (`GotRelaxed`), `memcpy` and `memset` hooks meeting DeepMind's contracts (`HooksOk`), and `Link.PlacedLib.LinkOk`. `StartupHooks aux env isSpace ea externs`: `getauxval`, `getenv`, `strtoul` meeting `Glibc.getauxvalSpec`, `Glibc.getenvSpec`, `Glibc.strtoulSpec`.
--   - **Start-up.** `armcapWords`, `capRes` (the capability word, read-only), `setupWords`, `setupSpec`, `setupAgainSpec`, `StartupOk`, `cpuidProbeSpec`.
--   - **The C AES, bit-sliced CTR, 4-bit GHASH and kernels.** `expandedKeyC`, `KeySchedOkC` (the key schedule of `AES_set_encrypt_key`, each 4-byte word byte-reversed), `setKeyCSpec`, `setKeyBadBitsSpecF`, `setKeyNullSpecF`, `encryptCSpec`, `bsCtrSpec`, `htable4`, `init4Spec`, `gmult4Spec`, `ghash4Spec`, `kernelSpecF` ([the companion mission](https://prove2.me/missions/Debian%20OpenSSL%27s%20AArch64%20AES-GCM%3A%20the%20provider%27s%20seal%20and%20open%20compute%20SP%20800-38D%27s%20GCM-AE%20and%20GCM-AD)'s kernel contract with the frame as a parameter), `armv8GcmSpec`.
--   - **gcm128.** `AesImpl` (`.v8`, `.c`), `KeyOk`, `blockFn`, `GcmCfg` (AES implementation and `pmull`), `CfgCpu`, `CtrFnOk`, `GcmRep` (now parameterized by the configuration), `GcmView`, `bulkCfg`, `gcmCtx`, `gcmCtxV`, `MresOk`, `ViewStep`, the sixteen contracts and `GcmOk`, as in the companion mission for every configuration.
--   - **The provider.** `tableAddr`, `ProvRep` (now with the CPU), `provEng`, `hwGcmSpec`, `provInitkeySpec`, `provSetivSpec`, `provAadSpec`, `provUpdateSpec`, `provFinalSpec`, `provOneShotSpec` (either table), `ProvOk`, `provRepOf`, `tableFns`, `TablesOk` (the two tables' contents).
--   - **The goal.** `AllCpuOk`: `StartupOk`, `TablesOk`, `ossl_prov_aes_hw_gcm` meets `hwGcmSpec`, and some `PRep` meets `ProvOk`.
--
--   Placement-free contracts of the companion mission (bundles `AesGcmDebian_Spec`, `AesGcmDebian_InputNoWrap`) are used as they are: `setKeySpec`, `encryptSpec`, `ctr32Spec`, `initV8Spec`, `gmultSpec`, `ghashSpec`, `BulkGhost`, `bulkMem`, `bulkMemPost`, `BulkOk`, `NoSignedWrap`, `GcmAbs`, `ctrBytes`, and the byte helpers. Stack frames are the largest over the configurations a contract covers, each checked by running every configuration with exactly that much stack mapped.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/armcap.c, crypto/arm64cpuid.pl, crypto/aes/aes_core.c, crypto/aes/asm/bsaes-armv8.pl, crypto/modes/gcm128.c, include/openssl/modes.h, include/crypto/aes_platform.h, providers/implementations/ciphers/cipher_aes_gcm_hw.c, cipher_aes_gcm_hw_armv8.inc and ciphercommon_gcm_hw.c

import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_b0.hex_63.Def_Glibc_Getauxval
import Definitions.hex_c0.hex_23.Def_Glibc_Getenv
import Definitions.hex_43.hex_39.Def_Glibc_Strtoul
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu

/-!
# Contracts of Debian OpenSSL's AArch64 AES-GCM on every CPU

The library is `opensslDebianAesGcmAllLib` (bundle `AesGcmDebianAll_PlacedObj`): eleven objects of
Debian's OpenSSL 3.5.9-1~deb13u1 `libcrypto.a` (arm64) linked into one text block. The semantics is
`Arm64.V2.Step Arm64.V2.isa cpu` (bundles `Arm64V2_*`): the CPU `cpu` is what Linux reports to a
process (`AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), and an instruction whose capability bit
`cpu` lacks raises `SIGILL`.

Every judgment quantifies over the CPU, over the placements of the library (`Placeable`) laid out as
a real link lays them out (`Link.PlacedLib.LinkOk`) with every GOT access relaxed (`GotRelaxed`, as a
static link does: every GOT access of the block names one of its functions or data objects), and
over the hooks that call, for `memcpy` and `memset`, functions meeting the shared contracts of bundle
`Musl_ExternHooks`. Each contract is stated with `UserSpace.Spec.within`: the bytes its precondition
owns or reads lie below `2^48`.

The reference functions (FIPS 197 AES, SP 800-38D GCM) are those of bundle `AesGcmDebian_Ref`; the
placement-free contracts of the bundles `AesGcmDebian_Spec` and `AesGcmDebian_InputNoWrap`
(`encryptSpec`, `ctr32Spec`, `gmultSpec`, …) are used as they are.
-/

namespace AesGcmDebianAll

open Arm64 Arm64.Obj AesGcmDebian Fips197 Sp80038D

/-! ## The library, its data and the link -/

/-- The library's read-only data objects in their initial state under `pl`, read-only. -/
def roData (pl : Placement) : SepProp :=
  sepAll ((opensslDebianAesGcmAllLib.data.filter (·.readOnly)).map fun d =>
    pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d)

/-- `spec` with the library's read-only data objects (`roData`) added to the precondition and to
the postcondition. -/
def withData {α : Type} (pl : Placement) (spec : Spec α) : Spec α :=
  { spec with
    pre := fun x s0 => spec.pre x s0 ∗ roData pl
    post := fun x s0 sf => spec.post x s0 sf ∗ roData pl }

/-- `spec` with the pure condition `P` added to the precondition. -/
def withPure {α : Type} (P : α → State → Prop) (spec : Spec α) : Spec α :=
  { spec with pre := fun x s0 => ⌜P x s0⌝ ∗ spec.pre x s0 }

/-- Under `pl`, the GOT access at `off` is relaxed by the linker, to `NOP` + `ADR`
(`pl.relax off`) or to `ADRP` + `ADD` (`pl.relax (off + 4)`). -/
def gotDirect (pl : Placement) (off : Nat) : Bool :=
  pl.relax off || pl.relax (off + 4)

/-- `pl` relaxes every GOT access of the text block. Each names a function or a data object of the
library, which a static link relaxes; the semantics has no GOT slot for either. -/
def GotRelaxed (pl : Placement) : Prop :=
  ∀ r ∈ opensslDebianAesGcmAllText.relocs, r.kind = .adrGotPage → gotDirect pl r.off = true

/-- The hooks `externs` call, for `memcpy`, a function meeting both
`VerifiedLibraries.Musl.cryptoMemcpySpec` and `VerifiedLibraries.Musl.cryptoMemcpyROSpec`, and for
`memset` a function meeting `VerifiedLibraries.Musl.cryptoMemsetSpec`. -/
def HooksOk (externs : String → Option (State → State)) : Prop :=
  HookSat externs "memcpy" VerifiedLibraries.Musl.cryptoMemcpySpec ∧
  HookSat externs "memcpy" VerifiedLibraries.Musl.cryptoMemcpyROSpec ∧
  HookSat externs "memset" VerifiedLibraries.Musl.cryptoMemsetSpec

/-- The hypotheses on a placement `pl` and hooks `externs` under which every contract is stated:
`Placeable`, `GotRelaxed`, `HooksOk` and `Link.PlacedLib.LinkOk`. -/
def EnvOk (pl : Placement) (externs : String → Option (State → State)) : Prop :=
  opensslDebianAesGcmAllLib.Placeable pl ∧ GotRelaxed pl ∧ HooksOk externs ∧
    Link.PlacedLib.LinkOk opensslDebianAesGcmAllLib pl externs

/-- Correctness of a function of the library on every CPU: `fnName` is a symbol of the text block,
and for every CPU `cpu`, placement `pl` and hooks `externs` with `EnvOk pl externs`, the v2 judgment
`Arm64.V2.subroutine_ok Arm64.V2.isa cpu` holds for the placed program at the address of `fnName`, for
`spec cpu pl` with the read-only data objects lent to the call (`withData`) and every address its
precondition owns or reads below `2^48` (`UserSpace.Spec.within`). -/
def internalOk {α : Type} (fnName : String) (spec : V2.Cpu → Placement → Spec α) : Prop :=
  fnName ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst ∧
  ∀ (cpu : V2.Cpu) (pl : Placement) (externs : String → Option (State → State)), EnvOk pl externs →
    V2.subroutine_ok V2.isa cpu (opensslDebianAesGcmAllLib.program pl externs)
      (opensslDebianAesGcmAllLib.fnAddr pl fnName) (UserSpace.Spec.within (withData pl (spec cpu pl)))

/-- `internalOk` for an exported function: `fnName` is also one of the library's exports. -/
def publicOk {α : Type} (fnName : String) (spec : V2.Cpu → Placement → Spec α) : Prop :=
  fnName ∈ opensslDebianAesGcmAllLib.exports ∧ internalOk fnName spec

/-- `spec` on the CPUs meeting `req`: `spec` with `req cpu` added to its precondition. -/
def onCpu {α : Type} (req : V2.Cpu → Prop) (spec : Spec α) : V2.Cpu → Placement → Spec α :=
  fun cpu _ => withPure (fun _ _ => req cpu) spec

/-! ## Start-up: `OPENSSL_cpuid_setup` -/

/-- The four 32-bit data objects of `crypto/armcap.c` under `pl`, owned: the static `trigger`,
`OPENSSL_armv8_rsa_neonized`, `OPENSSL_arm_midr` and `OPENSSL_armcap_P`, holding `t`, `r`, `m`, `c`. -/
def armcapWords (pl : Placement) (t r m c : BitVec 32) : SepProp :=
  (pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
    (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗
    (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 m) ∗ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c)

/-- The capability word `OPENSSL_armcap_P` under `pl`, holding `cap`, read-only. -/
def capRes (pl : Placement) (cap : BitVec 32) : SepProp :=
  pl.ρ "OPENSSL_armcap_P" ↦ᵣ leBytes 4 cap

/-- The name of the environment variable `OPENSSL_cpuid_setup` reads: the bytes of
`OPENSSL_armcap`. -/
def armcapName : List (BitVec 8) :=
  "OPENSSL_armcap".toList.map fun c => BitVec.ofNat 8 c.toNat

/-- The words `OPENSSL_cpuid_setup` leaves, from the load image, on `cpu`, with `ev` the value string
of `OPENSSL_armcap` (`none` when the variable is unset), read by `strtoul` with base `0` in a locale
whose white space is `isSpace`: `trigger = 1`; when `ev = some s`, `OPENSSL_armcap_P` is the low 32
bits of `(Glibc.strtoulRun isSpace s 0).value` and the other two words stay `0`; otherwise
`OPENSSL_armcap_P = capOf cpu`, `OPENSSL_arm_midr = midrOf cpu` and
`OPENSSL_armv8_rsa_neonized = rsaOf cpu`. -/
def setupWords (pl : Placement) (cpu : V2.Cpu) (ev : Option (List (BitVec 8)))
    (isSpace : BitVec 8 → Bool) : SepProp :=
  match ev with
  | some s => armcapWords pl 1#32 0#32 0#32 ((Glibc.strtoulRun isSpace s 0#32).value.truncate 32)
  | none => armcapWords pl 1#32 (rsaOf cpu) (midrOf cpu) (capOf cpu)

/-- `errno` after `OPENSSL_cpuid_setup` from the load image, entered with `errno = e`: what
`strtoul` sets for the value string `s` when `ev = some s` (else `e`); unchanged when the variable
is unset. -/
def setupErrno (ev : Option (List (BitVec 8))) (isSpace : BitVec 8 → Bool) (e : BitVec 32) :
    BitVec 32 :=
  match ev with
  | some s => (Glibc.strtoulRun isSpace s 0#32).errno.getD e
  | none => e

/-- Contract of `OPENSSL_cpuid_setup()` from the load image, on `cpu`, in the environment `env`, a
locale whose white space is `isSpace` and the calling thread's `errno` at `ea`, ghost `e`: entered with
the four `armcap.c` words zero (`armcapWords`), the value string of `OPENSSL_armcap` in `env`
(`Glibc.envValue`), `errno = e` and a frame of `32 + 4096` bytes, it returns with the words of
`setupWords` and `errno = setupErrno` (`ev` the value of `OPENSSL_armcap` in `env`), the value string
unchanged. -/
def setupSpec (env : Glibc.Environ) (isSpace : BitVec 8 → Bool) (ea : BitVec 64)
    (cpu : V2.Cpu) (pl : Placement) : Spec (BitVec 32) where
  pre e s0 :=
    armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.envValue env armcapName ∗ Glibc.errnoAt ea e ∗
      stackFrame s0 (32 + 4096)
  post e s0 _ :=
    let ev := (Glibc.envLookup env armcapName).map Prod.snd
    setupWords pl cpu ev isSpace ∗ Glibc.envValue env armcapName ∗
      Glibc.errnoAt ea (setupErrno ev isSpace e) ∗ stackFrame s0 (32 + 4096)

/-- Contract of `OPENSSL_cpuid_setup()` once it has run: entered with `trigger ≠ 0`, it returns with
the four words unchanged, using no stack. -/
def setupAgainSpec (pl : Placement) : Spec (BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  pre g _ := match g with
    | (t, r, m, c) => ⌜t ≠ 0⌝ ∗ armcapWords pl t r m c
  post g _ _ := match g with
    | (t, r, m, c) => armcapWords pl t r m c

/-- The hooks `externs` meet glibc's contracts for the three C library functions the start-up code
calls, for the answers `aux` of `getauxval`, the environment `env`, a locale whose white space is
`isSpace` and the calling thread's `errno` at `ea`: `getauxval` (`Glibc.getauxvalSpec`), `getenv`
(`Glibc.getenvSpec`) and `strtoul` (`Glibc.strtoulSpec`). -/
def StartupHooks (aux : BitVec 64 → Option (BitVec 64)) (env : Glibc.Environ)
    (isSpace : BitVec 8 → Bool) (ea : BitVec 64) (externs : String → Option (State → State)) : Prop :=
  HookSat externs "getauxval" (Glibc.getauxvalSpec aux ea) ∧
  HookSat externs "getenv" (Glibc.getenvSpec env) ∧
  HookSat externs "strtoul" (Glibc.strtoulSpec isSpace ea)

/-- `OPENSSL_cpuid_setup` is an export of the library and meets `setupSpec` and `setupAgainSpec` on
every CPU `cpu`, for every `getauxval` reporting `cpu` (`AT_HWCAP = 16` answers `cpu.hwcap`,
`AT_HWCAP2 = 26` answers `cpu.hwcap2`), environment `env` a process can have (`Glibc.EnvironOk`),
locale white space `isSpace`, `errno` address `ea`, placement `pl` and hooks `externs` with
`EnvOk pl externs` and `StartupHooks aux env isSpace ea externs`. -/
def StartupOk : Prop :=
  "OPENSSL_cpuid_setup" ∈ opensslDebianAesGcmAllLib.exports ∧
  ∀ (cpu : V2.Cpu) (aux : BitVec 64 → Option (BitVec 64)) (env : Glibc.Environ)
    (isSpace : BitVec 8 → Bool) (ea : BitVec 64)
    (pl : Placement) (externs : String → Option (State → State)),
    aux 16#64 = some cpu.hwcap → aux 26#64 = some cpu.hwcap2 → Glibc.EnvironOk env →
    EnvOk pl externs → StartupHooks aux env isSpace ea externs →
    let prog := opensslDebianAesGcmAllLib.program pl externs
    let a := opensslDebianAesGcmAllLib.fnAddr pl "OPENSSL_cpuid_setup"
    V2.subroutine_ok V2.isa cpu prog a
        (UserSpace.Spec.within (withData pl (setupSpec env isSpace ea cpu pl))) ∧
      V2.subroutine_ok V2.isa cpu prog a (UserSpace.Spec.within (withData pl (setupAgainSpec pl)))

/-- Contract of `_armv8_cpuid_probe()` on `cpu`: when `cpu` reports `HWCAP_CPUID`, it returns
`MIDR_EL1` (`cpu.midr`) in `x0`, using no stack. -/
def cpuidProbeSpec (cpu : V2.Cpu) (_pl : Placement) : Spec Unit where
  pre _ _ := ⌜cpu.has V2.Hwcap.CPUID = true⌝
  post _ _ sf := ⌜sf.readReg64 .x0 = cpu.midr⌝

/-! ## OpenSSL's C AES (`aes_core.c`)

`AES_set_encrypt_key` stores each 32-bit word of the key schedule as a native (little-endian)
integer read from the key bytes most significant byte first (`GETU32`), so in memory each 4-byte
word of FIPS 197's expanded key appears with its bytes reversed. -/

/-- FIPS 197's expanded key of `key` with the bytes of each 4-byte word reversed. -/
def expandedKeyC (key : List (BitVec 8)) : List (BitVec 8) :=
  let ek := expandedKey key
  (List.range (ek.length / 4)).flatMap fun i => ((ek.drop (4 * i)).take 4).reverse

/-- The 244 bytes `ks` are an `AES_KEY` in the format of `AES_set_encrypt_key` holding the key
schedule of `key` (16, 24 or 32 bytes): `expandedKeyC key` first, the round count as a
little-endian 32-bit integer at offset 240; the bytes in between are unconstrained. -/
def KeySchedOkC (key ks : List (BitVec 8)) : Prop :=
  KeyLenOk key.length ∧ ks.length = 244 ∧
  ks.take (16 * (rounds key.length + 1)) = expandedKeyC key ∧
  ks.drop 240 = leBytes 4 (BitVec.ofNat 32 (rounds key.length))

/-- Contract of `AES_set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) for a valid key, ghost
`(ro, uk, ks)`: as `setKeySpec`, with the key schedule in the format of `KeySchedOkC` and a stack
frame of `frame` bytes. -/
def setKeyCSpec (frame : Nat) : Spec (Bool × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, uk, ks) =>
      ⌜KeyLenOk uk.length ∧ (s0.readReg32 .x1).toNat = 8 * uk.length ∧ ks.length = 244 ∧
          s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0⌝ ∗
        bytesIn ro (s0.readReg64 .x0) uk ∗ (s0.readReg64 .x2 ↦ₛ ks) ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (ro, uk, _) =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗ bytesIn ro (s0.readReg64 .x0) uk ∗
        (∃∗ ks' : List (BitVec 8), ⌜KeySchedOkC uk ks'⌝ ∗ (s0.readReg64 .x2 ↦ₛ ks')) ∗
        stackFrame s0 frame

/-- Contract of an AES `set_encrypt_key(userKey, bits, key)` (`x0`, `w1`, `x2`) for a bad bit count,
with a stack frame of `frame` bytes: with both pointers nonzero and `bits` none of 128, 192, 256, it
returns `-2` in `w0`, touching no memory but its stack frame. -/
def setKeyBadBitsSpecF (frame : Nat) : Spec Unit where
  pre _ s0 :=
    ⌜s0.readReg64 .x0 ≠ 0 ∧ s0.readReg64 .x2 ≠ 0 ∧
        s0.readReg32 .x1 ≠ 128#32 ∧ s0.readReg32 .x1 ≠ 192#32 ∧ s0.readReg32 .x1 ≠ 256#32⌝ ∗
      stackFrame s0 frame
  post _ s0 sf := ⌜sf.readReg32 .x0 = 0xfffffffe#32⌝ ∗ stackFrame s0 frame

/-- Contract of an AES `set_encrypt_key(userKey, bits, key)` for a null pointer, with a stack frame
of `frame` bytes: with `userKey` or `key` zero, it returns `-1` in `w0`, touching no memory but its
stack frame. -/
def setKeyNullSpecF (frame : Nat) : Spec Unit where
  pre _ s0 := ⌜s0.readReg64 .x0 = 0 ∨ s0.readReg64 .x2 = 0⌝ ∗ stackFrame s0 frame
  post _ s0 sf := ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ stackFrame s0 frame

/-- Contract of `AES_encrypt(in, out, key)` (`x0`, `x1`, `x2`), ghost `(io, roK, key, ks, p, o)`: as
`encryptSpec`, with the key schedule in the format of `KeySchedOkC` and an 80-byte stack frame. -/
def encryptCSpec :
    Spec (Option Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (io, roK, key, ks, p, o) =>
      ⌜KeySchedOkC key ks ∧ p.length = 16 ∧ o.length = 16⌝ ∗
        ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) p o ∗ bytesIn roK (s0.readReg64 .x2) ks ∗
        stackFrame s0 80
  post g s0 _ :=
    match g with
    | (io, roK, key, ks, p, _) =>
      ioPost io (s0.readReg64 .x0) (s0.readReg64 .x1) p (encrypt key p) ∗
        bytesIn roK (s0.readReg64 .x2) ks ∗ stackFrame s0 80

/-- Contract of `ossl_bsaes_ctr32_encrypt_blocks(in, out, blocks, key, ivec)` (`x0`–`x4`), ghost
`(io, roK, roV, key, ks, x, o, ivb)`: as `ctr32Spec`, with the key schedule in the format of
`KeySchedOkC` and a stack frame of `bsFrame |key|` bytes. -/
def bsCtrSpec (bsFrame : Nat → Nat) :
    Spec (Option Bool × Bool × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (io, roK, roV, key, ks, x, o, ivb) =>
      ⌜KeySchedOkC key ks ∧ 1 ≤ (s0.readReg64 .x2).toNat ∧ x.length = 16 * (s0.readReg64 .x2).toNat ∧
          x.length ≤ 2 ^ 36 ∧ o.length = x.length ∧ ivb.length = 16⌝ ∗
        ioPre io (s0.readReg64 .x0) (s0.readReg64 .x1) x o ∗ bytesIn roK (s0.readReg64 .x3) ks ∗
        bytesIn roV (s0.readReg64 .x4) ivb ∗ stackFrame s0 (bsFrame key.length)
  post g s0 _ :=
    match g with
    | (io, roK, roV, key, ks, x, _, ivb) =>
      ioPost io (s0.readReg64 .x0) (s0.readReg64 .x1) x (gctr key (blockOfBytes ivb) x) ∗
        bytesIn roK (s0.readReg64 .x3) ks ∗ bytesIn roV (s0.readReg64 .x4) ivb ∗
        stackFrame s0 (bsFrame key.length)

/-! ## The 4-bit table GHASH of `gcm128.c` -/

/-- The 256-byte table of `gcm_init_4bit` for the hash subkey `H`: for `i = 0, …, 15`, the block
`P_i • H` (SP 800-38D §6.3), `P_i` the block whose first four bits are the bits of `i`, most
significant first, and the rest zero; each as two native 64-bit words, the high half first. -/
def htable4 (H : BitVec 128) : List (BitVec 8) :=
  (List.range 16).flatMap fun i =>
    let v := mul (BitVec.ofNat 128 i <<< 124) H
    leBytes 8 (v.extractLsb' 64 64) ++ leBytes 8 (v.extractLsb' 0 64)

/-- Contract of `gcm_init_4bit(Htable, H)` (`x0`, `x1`), ghost `(ro, H, ht)`: entered owning the 256
bytes `ht` at `Htable` and with `hNative H` at `H` (owned or read-only, by `ro`), and a stack frame
of `frame` bytes, it returns with `htable4 H` at `Htable`. -/
def init4Spec (frame : Nat) : Spec (Bool × BitVec 128 × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, H, ht) =>
      ⌜ht.length = 256⌝ ∗ (s0.readReg64 .x0 ↦ₛ ht) ∗ bytesIn ro (s0.readReg64 .x1) (hNative H) ∗
        stackFrame s0 frame
  post g s0 _ :=
    match g with
    | (ro, H, _) =>
      (s0.readReg64 .x0 ↦ₛ htable4 H) ∗ bytesIn ro (s0.readReg64 .x1) (hNative H) ∗ stackFrame s0 frame

/-- Contract of `gcm_gmult_4bit(Xi, Htable)` (`x0`, `x1`), ghost `(ro, H, xi)`: entered owning the
16-byte block `xi` at `Xi` and with `htable4 H` at `Htable` (owned or read-only, by `ro`), it returns
with the block `xi • H` at `Xi`. It uses no stack. -/
def gmult4Spec : Spec (Bool × BitVec 128 × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, H, xi) =>
      ⌜xi.length = 16⌝ ∗ (s0.readReg64 .x0 ↦ₛ xi) ∗ bytesIn ro (s0.readReg64 .x1) (htable4 H)
  post g s0 _ :=
    match g with
    | (ro, H, xi) =>
      (s0.readReg64 .x0 ↦ₛ bytesOfBlock (mul (blockOfBytes xi) H)) ∗
        bytesIn ro (s0.readReg64 .x1) (htable4 H)

/-- Contract of `gcm_ghash_4bit(Xi, Htable, inp, len)` (`x0`–`x3`), ghost `(roH, roI, H, xi, m)`:
entered owning the 16-byte block `xi` at `Xi`, with `htable4 H` at `Htable` and the `len` bytes `m` at
`inp` (each owned or read-only, by `roH`, `roI`), `len` a nonzero multiple of 16, it returns with
`ghashFrom H xi m` at `Xi`. It uses no stack. -/
def ghash4Spec : Spec (Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (roH, roI, H, xi, m) =>
      ⌜xi.length = 16 ∧ (s0.readReg64 .x3).toNat = m.length ∧ 16 ≤ m.length ∧ m.length % 16 = 0⌝ ∗
        (s0.readReg64 .x0 ↦ₛ xi) ∗ bytesIn roH (s0.readReg64 .x1) (htable4 H) ∗
        bytesIn roI (s0.readReg64 .x2) m
  post g s0 _ :=
    match g with
    | (roH, roI, H, xi, m) =>
      (s0.readReg64 .x0 ↦ₛ ghashFrom H xi m) ∗ bytesIn roH (s0.readReg64 .x1) (htable4 H) ∗
        bytesIn roI (s0.readReg64 .x2) m

/-! ## `CRYPTO_memcmp` -/

/-- Contract of `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`) with each buffer owned or read-only (by `roA`,
`roB`), ghost `(a, b, bs, cs)`: in the form of DeepMind's `cryptoBcmpSpec` (a stack allowance of
`externStack` bytes below the entry stack pointer), entered with the `len` bytes `bs` at `a` and as many
bytes `cs` at `b`, it returns in `w0` a value that is `0` exactly when `bs = cs`, both buffers
unchanged. `bcmpSpecRO false false` and `bcmpSpecRO true true` are `cryptoBcmpSpec` and
`cryptoBcmpROSpec` with the buffers written through `bytesIn`. -/
def bcmpSpecRO (roA roB : Bool) : Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)) :=
  VerifiedLibraries.Musl.cExtern
    (fun (p, q, bs, cs) s =>
      s.readReg64 .x0 = p ∧ s.readReg64 .x1 = q ∧
      s.readReg64 .x2 = BitVec.ofNat 64 bs.length ∧ cs.length = bs.length)
    (fun (p, q, bs, cs) => bytesIn roA p bs ∗ bytesIn roB q cs)
    (fun (p, q, bs, cs) sf =>
      ⌜(sf.readReg32 .x0 = 0#32 ↔ bs = cs)⌝ ∗ bytesIn roA p bs ∗ bytesIn roB q cs)

/-! ## The fused kernels -/

/-- Contract of a fused GCM kernel `(in, bitlen, out, Xi, ivec, key)` (`x0`–`x5`) for a key of `kl`
bytes, encrypting when `enc`, with a stack frame of `frame` bytes: with `BulkOk kl`,
`bitlen = 8 |x|`, and the input not crossing `2^63` (`NoSignedWrap`), it returns `|x|` in `x0` with
`bulkMemPost`. `kernelSpecNoWrap kl enc` is this contract with an 80-byte frame. -/
def kernelSpecF (frame kl : Nat) (enc : Bool) : Spec BulkGhost where
  pre g s0 :=
    ⌜NoSignedWrap (s0.readReg64 .x0) g.input.length ∧ BulkOk kl g ∧
        (s0.readReg64 .x1).toNat = 8 * g.input.length⌝ ∗
      bulkMem (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) g ∗ stackFrame s0 frame
  post g s0 sf :=
    ⌜(sf.readReg64 .x0).toNat = g.input.length⌝ ∗
      bulkMemPost enc (s0.readReg64 .x0) (s0.readReg64 .x2) (s0.readReg64 .x3) (s0.readReg64 .x4)
        (s0.readReg64 .x5) g ∗ stackFrame s0 frame

/-- Contract of `armv8_aes_gcm_{en,de}crypt(in, out, len, key, ivec, Xi)` (`x0`–`x5`, C) on `cpu`
under `pl`, ghost `(g, cap)`: with `BulkOk 0 g`, `|x| = 16 ⌊len / 16⌋`, the input not crossing `2^63`,
the capability word `cap` readable with `CapSound cpu cap`, `cpu` reporting FP, Advanced SIMD, AES and
PMULL, and a stack frame of `frame` bytes, it returns `|x|` in `x0` with `bulkMemPost`. -/
def armv8GcmSpec (frame : Nat) (enc : Bool) (cpu : V2.Cpu) (pl : Placement) :
    Spec (BulkGhost × BitVec 32) where
  pre gc s0 :=
    ⌜NoSignedWrap (s0.readReg64 .x0) gc.1.input.length ∧ BulkOk 0 gc.1 ∧
        gc.1.input.length = 16 * ((s0.readReg64 .x2).toNat / 16) ∧ CapSound cpu gc.2 ∧
        BaseCpu cpu ∧ cpu.has V2.Hwcap.AES = true ∧ cpu.has V2.Hwcap.PMULL = true⌝ ∗
      bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) gc.1 ∗ capRes pl gc.2 ∗ stackFrame s0 frame
  post gc s0 sf :=
    ⌜(sf.readReg64 .x0).toNat = gc.1.input.length⌝ ∗
      bulkMemPost enc (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) gc.1 ∗ capRes pl gc.2 ∗ stackFrame s0 frame

/-! ## `gcm128.c`: the streaming API

`GCM128_CONTEXT` is 448 bytes: `Yi` (offset 0), `EKi` (16), `EK0` (32), `len` (48: AAD bytes, 56:
message bytes), `Xi` (64), `H` (80), `Htable` (96, 256 bytes), `funcs` (352: `ginit`, 360: `ghash`,
368: `gmult`), `mres` (376), `ares` (380), `block` (384), `key` (392), `Xn` (400, 48 bytes).
`CRYPTO_gcm128_init` keys a context for one AES implementation, given as the `block` argument, and
one GHASH implementation, chosen by `ARMV8_PMULL` (bit 5 of `OPENSSL_armcap_P`). -/

/-- The AES implementation a context is keyed for: the ARMv8 Cryptographic Extension code of
`aesv8-armx` (`aes_v8_encrypt`; key schedule as in `KeySchedOk`), or the C code of `aes_core.c`
(`AES_encrypt`; key schedule as in `KeySchedOkC`). -/
inductive AesImpl where
  | v8
  | c
  deriving DecidableEq

/-- The key schedule `ks` of `key` in the format of the implementation. -/
def KeyOk : AesImpl → List (BitVec 8) → List (BitVec 8) → Prop
  | .v8, key, ks => KeySchedOk key ks
  | .c, key, ks => KeySchedOkC key ks

/-- The block function of the implementation. -/
def blockFn : AesImpl → String
  | .v8 => "aes_v8_encrypt"
  | .c => "AES_encrypt"

/-- The configuration of a context: its AES implementation, and whether its GHASH functions are
those of `ghashv8-armx` (`gcm_init_v8`, `gcm_gmult_v8`, `gcm_ghash_v8`, using `PMULL`) or the 4-bit
table functions of `gcm128.c` (`gcm_init_4bit`, `gcm_gmult_4bit`, `gcm_ghash_4bit`). -/
structure GcmCfg where
  impl : AesImpl
  pmull : Bool
  deriving DecidableEq

/-- `cpu` runs the code of configuration `cfg`: it reports FP and Advanced SIMD (`BaseCpu`), AES for
the ARMv8 AES code, and PMULL for the `PMULL` GHASH code. -/
def CfgCpu (cpu : V2.Cpu) (cfg : GcmCfg) : Prop :=
  BaseCpu cpu ∧ (cfg.impl = .v8 → cpu.has V2.Hwcap.AES = true) ∧
    (cfg.pmull = true → cpu.has V2.Hwcap.PMULL = true)

/-- The address `f` is a CTR function `cpu` runs for a context keyed for `impl`: for the ARMv8 AES
code `aes_v8_ctr32_encrypt_blocks`, or `aes_v8_ctr32_encrypt_blocks_unroll12_eor3` when `cpu` reports
SHA3; for the C AES code `ossl_bsaes_ctr32_encrypt_blocks`. -/
def CtrFnOk (cpu : V2.Cpu) (pl : Placement) (impl : AesImpl) (f : BitVec 64) : Prop :=
  match impl with
  | .v8 => f = opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks" ∨
      (f = opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" ∧
        cpu.has V2.Hwcap.SHA3 = true)
  | .c => f = opensslDebianAesGcmAllLib.fnAddr pl "ossl_bsaes_ctr32_encrypt_blocks"

/-- A representation predicate for `GCM128_CONTEXT`: `Rep cfg pl ctx ks cb st` says that the 448
bytes `cb` at `ctx`, under placement `pl`, keyed for configuration `cfg` with the `AES_KEY` at `ks`,
represent the state `st`. -/
abbrev GcmRep : Type :=
  GcmCfg → Placement → BitVec 64 → BitVec 64 → List (BitVec 8) → GcmAbs → Prop

/-- The context bytes `cb` at a block boundary of the message (`|C|` a multiple of 16), as the
provider's bulk path reads them: with `H = hashKey key`, `Yi` holds `inc_32` applied `1 + |C|/16`
times to `J_0`, `len` holds `|A|` and `|C|`, `Xi` holds `GHASH_H(pad(A) ‖ C)`, `Htable` begins with
`htable H`, `funcs.ghash` holds the address of `gcm_ghash_v8`, `mres` and `ares` are `0`, and `key` holds the address
`ks`. -/
def GcmView (pl : Placement) (ks : BitVec 64) (cb : List (BitVec 8))
    (key iv A C : List (BitVec 8)) : Prop :=
  let H := hashKey key
  C.length % 16 = 0 ∧
  cb.take 16 = bytesOfBlock (incN (1 + C.length / 16) (preCounter key iv)) ∧
    uAt 8 cb 48 = A.length ∧ uAt 8 cb 56 = C.length ∧
    (cb.drop 64).take 16 = bytesOfBlock (ghashBytes H (zeroPad16 A ++ C)) ∧
    (cb.drop 96).take 192 = htable H ∧
    uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat ∧
    uAt 4 cb 376 = 0 ∧ uAt 4 cb 380 = 0 ∧ uAt 8 cb 392 = ks.toNat

/-- The configuration whose contexts the provider's bulk path reads: ARMv8 AES and `PMULL` GHASH. -/
def bulkCfg : GcmCfg := ⟨.v8, true⟩

/-- The context at `ctx` represents `st` under `Rep` for `cfg`: 448 bytes `cb` there with
`Rep cfg pl ctx ks cb st`. -/
def gcmCtx (Rep : GcmRep) (cfg : GcmCfg) (pl : Placement) (ctx ks : BitVec 64) (st : GcmAbs) : SepProp :=
  ∃∗ cb : List (BitVec 8), ⌜cb.length = 448 ∧ Rep cfg pl ctx ks cb st⌝ ∗ (ctx ↦ₛ cb)

/-- As `gcmCtx`, and, for `bulkCfg` at a block boundary of the message (`|C|` a multiple of 16), also
`GcmView`. -/
def gcmCtxV (Rep : GcmRep) (cfg : GcmCfg) (pl : Placement) (ctx ks : BitVec 64)
    (key iv A C : List (BitVec 8)) : SepProp :=
  ∃∗ cb : List (BitVec 8),
    ⌜cb.length = 448 ∧ Rep cfg pl ctx ks cb ⟨key, some iv, A, some C⟩ ∧
      (cfg = bulkCfg → C.length % 16 = 0 → GcmView pl ks cb key iv A C)⌝ ∗ (ctx ↦ₛ cb)

/-- `mres` (offset 376) agrees with the message length modulo 16 in every represented state. -/
def MresOk (Rep : GcmRep) : Prop :=
  ∀ cfg pl ctx ks cb key iv A ct, Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩ →
    uAt 4 cb 376 % 16 = (ct.getD []).length % 16

/-- A `bulkCfg` context at a block boundary (`GcmView`) stays represented when only `Yi`, the message
length and `Xi` (bytes 0–15 and 56–79) change, to a block boundary further on (`GcmView` for the
longer message). This is how the provider's bulk path uses the context. -/
def ViewStep (Rep : GcmRep) : Prop :=
  ∀ pl ctx ks cb cb' key iv A C C', cb.length = 448 → cb'.length = 448 →
    Rep bulkCfg pl ctx ks cb ⟨key, some iv, A, some C⟩ → GcmView pl ks cb key iv A C →
    GcmView pl ks cb' key iv A (C ++ C') →
    (∀ i, 16 ≤ i → (i < 56 ∨ 80 ≤ i) → cb'.getD i 0 = cb.getD i 0) →
    Rep bulkCfg pl ctx ks cb' ⟨key, some iv, A, some (C ++ C')⟩

/-- Contract of `CRYPTO_gcm128_init(ctx, key, block)` (`x0`–`x2`) on `cpu` under `pl`, ghost
`(roK, cb, key, ks, cap, impl)`: entered owning 448 bytes `cb` at `ctx`, with an `AES_KEY` `ks` of `key`
in the format of `impl` at `key` (owned or read-only, by `roK`), `block` the block function of
`impl`, the capability word `cap` readable with `CapSound cpu cap`, `cpu` running the configuration
`⟨impl, bit 5 of cap⟩`, and a stack frame of `frame` bytes, it returns with the context representing
`GcmAbs.keyed key` for that configuration. -/
def gcmInitSpec (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × BitVec 32 × AesImpl) where
  pre g s0 :=
    match g with
    | (roK, cb, key, ks, cap, impl) =>
      ⌜cb.length = 448 ∧ KeyOk impl key ks ∧ CapSound cpu cap ∧ CfgCpu cpu ⟨impl, cap.getLsbD 5⟩ ∧
          s0.readReg64 .x2 = opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl)⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ bytesIn roK (s0.readReg64 .x1) ks ∗ capRes pl cap ∗
        stackFrame s0 frame
  post g s0 _ :=
    match g with
    | (roK, _, key, ks, cap, impl) =>
      gcmCtx Rep ⟨impl, cap.getLsbD 5⟩ pl (s0.readReg64 .x0) (s0.readReg64 .x1) (GcmAbs.keyed key) ∗
        bytesIn roK (s0.readReg64 .x1) ks ∗ capRes pl cap ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_setiv(ctx, iv, len)` (`x0`–`x2`) on `cpu` under `pl`, ghost
`(cfg, roK, kp, ks, st, roI, iv)`: entered with the context representing `st` for `cfg` (with the
`AES_KEY` at `kp`), `cpu` running `cfg`, the `AES_KEY` `ks` of `st.key` at `kp` (by `roK`), the `len`
bytes `iv` at `iv` (by `roI`), `8 len < 2^64`, and a stack frame of `frame` bytes, it returns with
the context representing `⟨st.key, some iv, [], none⟩`. -/
def gcmSetivSpec (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × Bool × BitVec 64 × List (BitVec 8) × GcmAbs × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (cfg, roK, kp, ks, st, roI, iv) =>
      ⌜CfgCpu cpu cfg ∧ KeyOk cfg.impl st.key ks ∧ (s0.readReg64 .x2).toNat = iv.length ∧
          8 * iv.length < 2 ^ 64⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp st ∗ bytesIn roK kp ks ∗
        bytesIn roI (s0.readReg64 .x1) iv ∗ stackFrame s0 frame
  post g s0 _ :=
    match g with
    | (cfg, roK, kp, ks, st, roI, iv) =>
      gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨st.key, some iv, [], none⟩ ∗ bytesIn roK kp ks ∗
        bytesIn roI (s0.readReg64 .x1) iv ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_aad(ctx, aad, len)` (`x0`–`x2`) on `cpu` under `pl`, ghost
`(cfg, kp, key, iv, A, ro, a)`: entered with the context representing `⟨key, some iv, A, none⟩` for
`cfg` (no encryption or decryption call yet), `cpu` running `cfg`, the `len` bytes `a` at `aad` (by
`ro`), `|A| + |a| ≤ 2^61`, and a stack frame of `frame` bytes, it returns `0` in `w0` with the context
representing `⟨key, some iv, A ++ a, none⟩`. -/
def gcmAadSpec (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Bool ×
      List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (cfg, kp, key, iv, A, ro, a) =>
      ⌜CfgCpu cpu cfg ∧ (s0.readReg64 .x2).toNat = a.length ∧ A.length + a.length ≤ 2 ^ 61⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨key, some iv, A, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (cfg, kp, key, iv, A, ro, a) =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗ gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨key, some iv, A ++ a, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 frame

/-- The ghost state of a `gcm128` encryption or decryption call:
`(cfg, roK, kp, ks, key, iv, A, ct, io, x, o)`. -/
abbrev CryptGhost : Type :=
  GcmCfg × Bool × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
    Option (List (BitVec 8)) × Option Bool × List (BitVec 8) × List (BitVec 8)

/-- Contract of `CRYPTO_gcm128_{en,de}crypt(ctx, in, out, len)` (`x0`–`x3`; encrypting when `enc`)
and, when `ctr`, of `CRYPTO_gcm128_{en,de}crypt_ctr32(ctx, in, out, len, stream)` (`stream` in `x4` a
CTR function `cpu` runs for the context's AES implementation, `CtrFnOk`), on `cpu` under `pl`, with a
stack frame of `frame` bytes, ghost `(cfg, roK, kp, ks, key, iv, A, ct, io, x, o)`, `C` the ciphertext
so far (`ct.getD []`): entered with the context representing `⟨key, some iv, A, ct⟩` for `cfg`, `cpu`
running `cfg`, the `AES_KEY` `ks` of `key` at `kp` (by `roK`), the `len` bytes `x` at `in` and `o` at
`out` (mode `io`), and `|C| + len ≤ 2^36 − 32`, it returns `0` in `w0`, with `y = ctrBytes key iv |C| x`
at `out` and the context representing `⟨key, some iv, A, some (C ++ c)⟩`, `c` the ciphertext (`y`
when encrypting, `x` when decrypting), and in `GcmView` form when `cfg = bulkCfg` and `|C ++ c|` is
a multiple of 16. -/
def gcmCryptSpec (enc ctr : Bool) (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec CryptGhost where
  pre g s0 :=
    match g with
    | (cfg, roK, kp, ks, key, iv, A, ct, io, x, o) =>
      ⌜CfgCpu cpu cfg ∧ KeyOk cfg.impl key ks ∧ (s0.readReg64 .x3).toNat = x.length ∧
          o.length = x.length ∧ (ct.getD []).length + x.length ≤ 2 ^ 36 - 32 ∧
          (ctr = true → CtrFnOk cpu pl cfg.impl (s0.readReg64 .x4))⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ bytesIn roK kp ks ∗
        ioPre io (s0.readReg64 .x1) (s0.readReg64 .x2) x o ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (cfg, roK, kp, ks, key, iv, A, ct, io, x, _) =>
      let C := ct.getD []
      let y := ctrBytes key iv C.length x
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗
        gcmCtxV Rep cfg pl (s0.readReg64 .x0) kp key iv A (C ++ if enc then y else x) ∗
        bytesIn roK kp ks ∗ ioPost io (s0.readReg64 .x1) (s0.readReg64 .x2) x y ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_finish(ctx, tag, len)` (`x0`–`x2`) on `cpu` under `pl`, ghost
`(cfg, kp, key, iv, A, ct, roT, t)`: entered with the context representing `⟨key, some iv, A, ct⟩` for
`cfg`, `cpu` running `cfg`, the `len ≤ 16` bytes `t` at a nonzero `tag` (owned or read-only, by `roT`),
and a stack frame of `frame` bytes, it returns in `w0` a value that is `0` iff `t` is the first `len` bytes of the tag block
`GCTR_K(J_0, S)` of `A` and the ciphertext `ct.getD []`, with the context representing
`GcmAbs.keyed key`. -/
def gcmFinishSpec (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (cfg, kp, key, iv, A, ct, roT, t) =>
      ⌜CfgCpu cpu cfg ∧ (s0.readReg64 .x2).toNat = t.length ∧ t.length ≤ 16 ∧ s0.readReg64 .x1 ≠ 0⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ bytesIn roT (s0.readReg64 .x1) t ∗
        stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (cfg, kp, key, iv, A, ct, roT, t) =>
      ⌜sf.readReg32 .x0 = 0#32 ↔ t = (tagBlock key iv A (ct.getD [])).take t.length⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp (GcmAbs.keyed key) ∗ bytesIn roT (s0.readReg64 .x1) t ∗
        stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_tag(ctx, tag, len)` (`x0`–`x2`) on `cpu` under `pl`, ghost
`(cfg, kp, key, iv, A, ct, t)`: entered with the context representing `⟨key, some iv, A, ct⟩` for
`cfg`, `cpu` running `cfg`, the `min len 16` bytes `t` owned at `tag`, and a stack frame of `frame`
bytes, it returns with the first `min len 16` bytes of the tag block `GCTR_K(J_0, S)` of `A` and the
ciphertext `ct.getD []` at `tag` and the context representing `GcmAbs.keyed key`. -/
def gcmTagSpec (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (cfg, kp, key, iv, A, ct, t) =>
      ⌜CfgCpu cpu cfg ∧ t.length = min (s0.readReg64 .x2).toNat 16⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ (s0.readReg64 .x1 ↦ₛ t) ∗
        stackFrame s0 frame
  post g s0 _ :=
    match g with
    | (cfg, kp, key, iv, A, ct, t) =>
      gcmCtx Rep cfg pl (s0.readReg64 .x0) kp (GcmAbs.keyed key) ∗
        (s0.readReg64 .x1 ↦ₛ (tagBlock key iv A (ct.getD [])).take t.length) ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_aad(ctx, aad, len)` after message bytes, on `cpu` under `pl`, ghost
`(cfg, kp, cb, st)`: entered with 448 context bytes `cb` at `ctx` representing for `cfg` a state `st`
whose ciphertext is nonempty, and a stack frame of `frame` bytes, it returns `-2` in `w0` with the
context bytes unchanged. -/
def gcmAadLateSpec (frame : Nat) (Rep : GcmRep) (_cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × GcmAbs) where
  pre g s0 :=
    match g with
    | (cfg, kp, cb, st) =>
      ⌜cb.length = 448 ∧ Rep cfg pl (s0.readReg64 .x0) kp cb st ∧ (st.ct.getD []) ≠ []⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (_, _, cb, _) => ⌜sf.readReg32 .x0 = 0xfffffffe#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_aad(ctx, aad, len)` past the AAD limit, on `cpu` under `pl`, ghost
`(cfg, kp, cb, key, iv, A)`: entered with 448 context bytes `cb` at `ctx` representing
`⟨key, some iv, A, none⟩` for `cfg`, `|A| + len > 2^61`, and a stack frame of `frame` bytes, it returns
`-1` in `w0` with the context bytes unchanged. -/
def gcmAadLongSpec (frame : Nat) (Rep : GcmRep) (_cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (cfg, kp, cb, key, iv, A) =>
      ⌜cb.length = 448 ∧ Rep cfg pl (s0.readReg64 .x0) kp cb ⟨key, some iv, A, none⟩ ∧
          2 ^ 61 < A.length + (s0.readReg64 .x2).toNat⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (_, _, cb, _, _, _) =>
      ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_{en,de}crypt[_ctr32]` past the message limit, on `cpu` under `pl`,
with a stack frame of `frame` bytes, ghost `(cfg, kp, cb, key, iv, A, ct)`: entered with 448 context
bytes `cb` at `ctx` representing `⟨key, some iv, A, ct⟩` for `cfg` and `|ct.getD []| + len > 2^36 − 32`,
it returns `-1` in `w0` with the context bytes unchanged, reading neither buffer. -/
def gcmCryptLongSpec (frame : Nat) (Rep : GcmRep) (_cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8))) where
  pre g s0 :=
    match g with
    | (cfg, kp, cb, key, iv, A, ct) =>
      ⌜cb.length = 448 ∧ Rep cfg pl (s0.readReg64 .x0) kp cb ⟨key, some iv, A, ct⟩ ∧
          2 ^ 36 - 32 < (ct.getD []).length + (s0.readReg64 .x3).toNat⌝ ∗
        (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (_, _, cb, _, _, _, _) =>
      ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb) ∗ stackFrame s0 frame

/-- Contract of `CRYPTO_gcm128_finish(ctx, tag, len)` with a null `tag` or `len > 16`, on `cpu` under
`pl`, ghost `(cfg, kp, key, iv, A, ct)`: entered with the context representing `⟨key, some iv, A, ct⟩`
for `cfg`, `cpu` running `cfg`, and a stack frame of `frame` bytes, it returns `-1` in `w0`, reading no
tag, with the context representing `GcmAbs.keyed key`. -/
def gcmFinishBadSpec (frame : Nat) (Rep : GcmRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8))) where
  pre g s0 :=
    match g with
    | (cfg, kp, key, iv, A, ct) =>
      ⌜CfgCpu cpu cfg ∧ (s0.readReg64 .x1 = 0 ∨ 16 < (s0.readReg64 .x2).toNat)⌝ ∗
        gcmCtx Rep cfg pl (s0.readReg64 .x0) kp ⟨key, some iv, A, ct⟩ ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (cfg, kp, key, _, _, _) =>
      ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗ gcmCtx Rep cfg pl (s0.readReg64 .x0) kp (GcmAbs.keyed key) ∗
        stackFrame s0 frame

/-- The `gcm128` streaming API over the representation `Rep`, for every configuration: `MresOk`,
`ViewStep`, and the contracts of `CRYPTO_gcm128_init`, `_setiv`, `_aad`, `_encrypt`, `_decrypt`,
`_encrypt_ctr32`, `_decrypt_ctr32`, `_finish` and `_tag`, and their refusals: `_aad` after message
bytes (`-2`) or past the AAD limit (`-1`), the four encryption and decryption calls past the message
limit (`-1`), and `_finish` with a null tag or more than 16 tag bytes (`-1`). -/
def GcmOk (Rep : GcmRep) : Prop :=
  MresOk Rep ∧ ViewStep Rep ∧
  publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 Rep) ∧
  publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec 160 Rep) ∧
  publicOk "CRYPTO_gcm128_aad" (gcmAadSpec 64 Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt" (gcmCryptSpec true false 256 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt" (gcmCryptSpec false false 224 Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptSpec true true 1888 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptSpec false true 1888 Rep) ∧
  publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec 4176 Rep) ∧
  publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 Rep) ∧
  publicOk "CRYPTO_gcm128_aad" (gcmAadLateSpec 64 Rep) ∧
  publicOk "CRYPTO_gcm128_aad" (gcmAadLongSpec 64 Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt" (gcmCryptLongSpec 256 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt" (gcmCryptLongSpec 224 Rep) ∧
  publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptLongSpec 1888 Rep) ∧
  publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptLongSpec 1888 Rep) ∧
  publicOk "CRYPTO_gcm128_finish" (gcmFinishBadSpec 4176 Rep)

/-! ## The provider (`cipher_aes_gcm_hw.c`, `cipher_aes_gcm_hw_armv8.inc`, `ciphercommon_gcm_hw.c`)

`PROV_AES_GCM_CTX` is 960 bytes. The contracts own three parts of it: the parameters (offsets 0–87:
`mode`, `keylen`, `ivlen`, `taglen` at 24, …, the bit fields at 84 with `enc` in bit 0 and `key_set`
in bit 2 of byte 84), `libctx` and `hw` (232–247), and the engine (248–959: `gcm` at 248, `ctr` at
696, the `AES_KEY` at 704). The IV buffer `iv` (88–215) and the tag buffer `buf` (216–231), which the
EVP layer passes back to these functions as arguments, are not part of them.

`ossl_prov_aes_hw_gcm` returns one of two tables of the data object `.data.rel.ro` of
`cipher_aes_gcm_hw.o`: `armv8_aes_gcm` (offset 0) and `aes_gcm` (offset 48). They share every entry
but the first, the `initkey` function. -/

/-- The address of the provider table `armv8_aes_gcm`; the table `aes_gcm` is 48 bytes further. -/
def tableAddr (pl : Placement) : BitVec 64 := pl.ρ "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro"

/-- A representation predicate for the engine part of `PROV_AES_GCM_CTX` on a CPU: `PRep cpu pl ctx eb st`
says that on `cpu` the 712 bytes `eb` at `ctx + 248` represent the state `st`. -/
abbrev ProvRep : Type := V2.Cpu → Placement → BitVec 64 → List (BitVec 8) → GcmAbs → Prop

/-- The engine of the provider context at `ctx` represents `st` on `cpu` under `PRep`. -/
def provEng (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) (ctx : BitVec 64) (st : GcmAbs) : SepProp :=
  ∃∗ eb : List (BitVec 8), ⌜eb.length = 712 ∧ PRep cpu pl ctx eb st⌝ ∗ ((ctx + 248#64) ↦ₛ eb)

/-- Contract of `ossl_prov_aes_hw_gcm(keybits)` under `pl`, ghost `cap`: with the capability word
`cap` readable, it returns in `x0` the address of the table `armv8_aes_gcm` when bits 2 (`ARMV8_AES`)
and 5 (`ARMV8_PMULL`) of `cap` are set, and otherwise that of the table `aes_gcm`. It uses no stack. -/
def hwGcmSpec (_cpu : V2.Cpu) (pl : Placement) : Spec (BitVec 32) where
  pre cap _ := capRes pl cap
  post cap _ sf :=
    ⌜sf.readReg64 .x0 =
      (if cap.getLsbD 2 && cap.getLsbD 5 then tableAddr pl else tableAddr pl + 48#64)⌝ ∗ capRes pl cap

/-- The contract of an `initkey(ctx, key, keylen)` entry (`x0`–`x2`) on `cpu` under `pl`, with the
CPU condition `req` and a stack frame of `frame` bytes, ghost `(pm, eb, ro, key, cap)`: entered owning
the 88 parameter bytes `pm` and 712 engine bytes `eb` of the context, with the `keylen` bytes `key` at a
nonzero `key` (by `ro`), `keylen` 16, 24 or 32, `ctx + 704` nonzero, the capability word `cap` readable
with `CapSound cpu cap`, and `req cpu`, it returns `1` in `w0`, with `key_set` set in the parameters
and the engine representing `GcmAbs.keyed key`. -/
def provInitkeySpec (req : V2.Cpu → Prop) (frame : Nat) (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, eb, ro, key, cap) =>
      ⌜pm.length = 88 ∧ eb.length = 712 ∧ KeyLenOk key.length ∧
          (s0.readReg64 .x2).toNat = key.length ∧ s0.readReg64 .x1 ≠ 0 ∧ s0.readReg64 .x0 + 704#64 ≠ 0 ∧
          CapSound cpu cap ∧ req cpu⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ ((s0.readReg64 .x0 + 248#64) ↦ₛ eb) ∗
        bytesIn ro (s0.readReg64 .x1) key ∗ capRes pl cap ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (pm, _, ro, key, cap) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ setKeySet pm) ∗
        provEng PRep cpu pl (s0.readReg64 .x0) (GcmAbs.keyed key) ∗ bytesIn ro (s0.readReg64 .x1) key ∗
        capRes pl cap ∗ stackFrame s0 frame

/-- Contract of `ossl_gcm_setiv(ctx, iv, ivlen)` (`x0`–`x2`) on `cpu` under `pl`, ghost `(st, ro, iv)`:
entered with `cpu` reporting FP and Advanced SIMD, the engine representing `st`, the `ivlen` bytes `iv`
at `iv` (by `ro`), `8 ivlen < 2^64`, and a stack frame of `frame` bytes, it returns `1` in `w0` with the
engine representing `⟨st.key, some iv, [], none⟩`. -/
def provSetivSpec (frame : Nat) (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmAbs × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (st, ro, iv) =>
      ⌜BaseCpu cpu ∧ (s0.readReg64 .x2).toNat = iv.length ∧ 8 * iv.length < 2 ^ 64⌝ ∗
        provEng PRep cpu pl (s0.readReg64 .x0) st ∗ bytesIn ro (s0.readReg64 .x1) iv ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (st, ro, iv) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ provEng PRep cpu pl (s0.readReg64 .x0) ⟨st.key, some iv, [], none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) iv ∗ stackFrame s0 frame

/-- Contract of `ossl_gcm_aad_update(ctx, aad, aad_len)` (`x0`–`x2`) on `cpu` under `pl`, ghost
`(key, iv, A, ro, a)`: entered with `cpu` reporting FP and Advanced SIMD, the engine representing
`⟨key, some iv, A, none⟩`, the `aad_len` bytes `a` at `aad` (by `ro`), `|A| + |a| ≤ 2^61`, and a stack
frame of `frame` bytes, it returns `1` in `w0` with the engine representing
`⟨key, some iv, A ++ a, none⟩`. -/
def provAadSpec (frame : Nat) (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (key, iv, A, ro, a) =>
      ⌜BaseCpu cpu ∧ (s0.readReg64 .x2).toNat = a.length ∧ A.length + a.length ≤ 2 ^ 61⌝ ∗
        provEng PRep cpu pl (s0.readReg64 .x0) ⟨key, some iv, A, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (key, iv, A, ro, a) =>
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ provEng PRep cpu pl (s0.readReg64 .x0) ⟨key, some iv, A ++ a, none⟩ ∗
        bytesIn ro (s0.readReg64 .x1) a ∗ stackFrame s0 frame

/-- Contract of `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`x0`–`x3`) on `cpu` under `pl`,
ghost `(pm, key, iv, A, ct, io, x, o, cap)`, `C = ct.getD []`: entered with `cpu` reporting FP and
Advanced SIMD, owning the parameter bytes `pm`, with the engine representing `⟨key, some iv, A, ct⟩`,
the `len` bytes `x` at `in` (not crossing `2^63`, `NoSignedWrap`) and `o` at `out` (mode `io`),
`|C| + len ≤ 2^36 − 32`, the capability word `cap` readable with `CapSound cpu cap`, and a stack frame
of `frame` bytes, it returns `1` in `w0`, with `y = ctrBytes key iv |C| x` at `out`, `pm` unchanged and
the engine representing `⟨key, some iv, A, some (C ++ c)⟩`, `c` the ciphertext (`y` when the `enc` bit
of `pm` is set, else `x`). -/
def provUpdateSpec (frame : Nat) (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × Option Bool × List (BitVec 8) × List (BitVec 8) × BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, key, iv, A, ct, io, x, o, cap) =>
      ⌜BaseCpu cpu ∧ pm.length = 88 ∧ (s0.readReg64 .x2).toNat = x.length ∧ o.length = x.length ∧
          NoSignedWrap (s0.readReg64 .x1) x.length ∧
          (ct.getD []).length + x.length ≤ 2 ^ 36 - 32 ∧ CapSound cpu cap⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ provEng PRep cpu pl (s0.readReg64 .x0) ⟨key, some iv, A, ct⟩ ∗
        ioPre io (s0.readReg64 .x1) (s0.readReg64 .x3) x o ∗ capRes pl cap ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (pm, key, iv, A, ct, io, x, _, cap) =>
      let C := ct.getD []
      let y := ctrBytes key iv C.length x
      ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ pm) ∗
        provEng PRep cpu pl (s0.readReg64 .x0) ⟨key, some iv, A, some (C ++ if encBit pm then y else x)⟩ ∗
        ioPost io (s0.readReg64 .x1) (s0.readReg64 .x3) x y ∗ capRes pl cap ∗ stackFrame s0 frame

/-- Contract of `ossl_gcm_cipher_final(ctx, tag)` (`x0`, `x1`) on `cpu` under `pl`, ghost
`(pm, key, iv, A, ct, t)`: entered with `cpu` reporting FP and Advanced SIMD, owning the parameter bytes
`pm`, with the engine representing `⟨key, some iv, A, ct⟩`, the bytes `t` owned at a nonzero `tag` (16
of them when the `enc` bit of `pm` is set, else `taglen ≤ 16` of them), and a stack frame of `frame`
bytes, it returns with the engine representing `GcmAbs.keyed key` and, with `T` the tag block
`GCTR_K(J_0, S)` of `A` and the ciphertext `ct.getD []`: when encrypting, `1` in `w0`, the 16 bytes of
`T` at `tag` and `taglen` set to 16; when decrypting, `1` in `w0` if `t` is the first `taglen` bytes of
`T` and `0` otherwise, `t` and `pm` unchanged. -/
def provFinalSpec (frame : Nat) (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8)) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (pm, key, iv, A, ct, t) =>
      ⌜BaseCpu cpu ∧ pm.length = 88 ∧ s0.readReg64 .x1 ≠ 0 ∧
          (if encBit pm then t.length = 16 else t.length = taglenOf pm ∧ taglenOf pm ≤ 16)⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗ provEng PRep cpu pl (s0.readReg64 .x0) ⟨key, some iv, A, ct⟩ ∗
        (s0.readReg64 .x1 ↦ₛ t) ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (pm, key, iv, A, ct, t) =>
      let T := tagBlock key iv A (ct.getD [])
      (if encBit pm then
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ setTaglen16 pm) ∗
          (s0.readReg64 .x1 ↦ₛ T.take 16)
      else
        ⌜sf.readReg32 .x0 = (if t = T.take t.length then 1#32 else 0#32)⌝ ∗
          (s0.readReg64 .x0 ↦ₛ pm) ∗ (s0.readReg64 .x1 ↦ₛ t)) ∗
        provEng PRep cpu pl (s0.readReg64 .x0) (GcmAbs.keyed key) ∗ stackFrame s0 frame

/-- Contract of `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` (`x0`–`x7`) on
`cpu` under `pl`, ghost `(pm, lc, gen, key, iv, A, ro, a, io, x, o, t, cap)`: entered with `cpu`
reporting FP and Advanced SIMD, owning the parameter bytes `pm` and the 16 bytes `lc ++ hw`, `hw` the
address of the table `armv8_aes_gcm` (`gen = false`) or `aes_gcm` (`gen = true`), with the engine
representing `⟨key, some iv, A, none⟩`, the `aad_len` bytes `a` at `aad` (by `ro`), `|A| + |a| ≤ 2^61`, the
`in_len` bytes `x` at `in` (not crossing `2^63`) and `o` at `out` (mode `io`), `in_len ≤ 2^36 − 32`, the
16 bytes `t` owned at a nonzero `tag`, the capability word `cap` readable with `CapSound cpu cap`, and a
stack frame of `frame` bytes, it returns with `y = ctrBytes key iv 0 x` at `out`, `taglen` set to 16,
`lc ++ hw` unchanged, the engine representing `GcmAbs.keyed key` and, with `T` the tag block of
`A ++ a` and the ciphertext: when encrypting, `1` in `w0` and `T` at `tag`; when decrypting, `1` in
`w0` if `t = T` and `0` otherwise, `t` unchanged. -/
def provOneShotSpec (frame : Nat) (PRep : ProvRep) (cpu : V2.Cpu) (pl : Placement) :
    Spec (List (BitVec 8) × List (BitVec 8) × Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Bool × List (BitVec 8) × Option Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      BitVec 32) where
  pre g s0 :=
    match g with
    | (pm, lc, gen, key, iv, A, ro, a, io, x, o, t, cap) =>
      ⌜BaseCpu cpu ∧ pm.length = 88 ∧ lc.length = 8 ∧ (s0.readReg64 .x2).toNat = a.length ∧
          A.length + a.length ≤ 2 ^ 61 ∧ (s0.readReg64 .x4).toNat = x.length ∧ o.length = x.length ∧
          NoSignedWrap (s0.readReg64 .x3) x.length ∧
          x.length ≤ 2 ^ 36 - 32 ∧ t.length = 16 ∧ s0.readReg64 .x6 ≠ 0 ∧ CapSound cpu cap⌝ ∗
        (s0.readReg64 .x0 ↦ₛ pm) ∗
        ((s0.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl + if gen then 48#64 else 0#64))) ∗
        provEng PRep cpu pl (s0.readReg64 .x0) ⟨key, some iv, A, none⟩ ∗ bytesIn ro (s0.readReg64 .x1) a ∗
        ioPre io (s0.readReg64 .x3) (s0.readReg64 .x5) x o ∗ (s0.readReg64 .x6 ↦ₛ t) ∗
        capRes pl cap ∗ stackFrame s0 frame
  post g s0 sf :=
    match g with
    | (pm, lc, gen, key, iv, A, ro, a, io, x, _, t, cap) =>
      let y := ctrBytes key iv 0 x
      let T := (tagBlock key iv (A ++ a) (if encBit pm then y else x)).take 16
      (if encBit pm then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x6 ↦ₛ T)
       else ⌜sf.readReg32 .x0 = (if t = T then 1#32 else 0#32)⌝ ∗ (s0.readReg64 .x6 ↦ₛ t)) ∗
        (s0.readReg64 .x0 ↦ₛ setTaglen16 pm) ∗
        ((s0.readReg64 .x0 + 232#64) ↦ₛ (lc ++ leBytes 8 (tableAddr pl + if gen then 48#64 else 0#64))) ∗
        provEng PRep cpu pl (s0.readReg64 .x0) (GcmAbs.keyed key) ∗ bytesIn ro (s0.readReg64 .x1) a ∗
        ioPost io (s0.readReg64 .x3) (s0.readReg64 .x5) x y ∗ capRes pl cap ∗ stackFrame s0 frame

/-- The provider over the engine representation `PRep`, on every CPU: both `initkey` entries
(`armv8_aes_gcm_initkey` on a CPU reporting FP, Advanced SIMD and AES; `aes_gcm_initkey` on a CPU
reporting FP and Advanced SIMD), and `ossl_gcm_setiv`, `ossl_gcm_aad_update`,
`generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final` and `ossl_gcm_one_shot`, which both tables
share. -/
def ProvOk (PRep : ProvRep) : Prop :=
  internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
    (provInitkeySpec ReqAes 4176 PRep) ∧
  internalOk "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" (provInitkeySpec BaseCpu 4176 PRep) ∧
  publicOk "ossl_gcm_setiv" (provSetivSpec 176 PRep) ∧
  publicOk "ossl_gcm_aad_update" (provAadSpec 80 PRep) ∧
  internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" (provUpdateSpec 1952 PRep) ∧
  publicOk "ossl_gcm_cipher_final" (provFinalSpec 4256 PRep) ∧
  publicOk "ossl_gcm_one_shot" (provOneShotSpec 4320 PRep)

/-- The provider representation built from a `gcm128` representation `Rep`: for some configuration
`cfg` that `cpu` runs, the `gcm` bytes represent `st` for `cfg` with the `AES_KEY` at `ctx + 704`, which
holds the key schedule of `st.key` in the format of `cfg`, and `ctr` is a CTR function `cpu` runs for
that format (`CtrFnOk`) or, for the C AES code, `NULL`. -/
def provRepOf (Rep : GcmRep) : ProvRep := fun cpu pl ctx eb st =>
  ∃ cfg : GcmCfg, CfgCpu cpu cfg ∧
    Rep cfg pl (ctx + 248#64) (ctx + 704#64) (eb.take 448) st ∧
    KeyOk cfg.impl st.key ((eb.drop 456).take 244) ∧
    (CtrFnOk cpu pl cfg.impl (BitVec.ofNat 64 (uAt 8 eb 448)) ∨ (cfg.impl = .c ∧ uAt 8 eb 448 = 0))

/-- The functions of the two provider tables, in order: `armv8_aes_gcm` (`armv8_aes_gcm_initkey`,
`ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final`,
`ossl_gcm_one_shot`), then `aes_gcm` (the same with `aes_gcm_initkey` first). -/
def tableFns : List String :=
  ["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv", "ossl_gcm_aad_update",
   "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_cipher_final", "ossl_gcm_one_shot",
   "aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv", "ossl_gcm_aad_update",
   "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_cipher_final", "ossl_gcm_one_shot"]

/-- Under every placement `pl`, the library's data object `.data.rel.ro` of `cipher_aes_gcm_hw.o`
(at `tableAddr pl`) holds the two provider tables: the 96 bytes of the addresses of `tableFns`, each
as a little-endian 64-bit word. -/
def TablesOk : Prop :=
  ∀ pl : Placement,
    (opensslDebianAesGcmAllLib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map
        (opensslDebianAesGcmAllLib.patchedData pl) =
      some (tableFns.flatMap fun f => leBytes 8 (opensslDebianAesGcmAllLib.fnAddr pl f))

/-! ## The goal -/

/-- Debian OpenSSL's AArch64 AES-GCM provider on every CPU: `OPENSSL_cpuid_setup` meets its
contracts (`StartupOk`); the two provider tables hold their functions (`TablesOk`);
`ossl_prov_aes_hw_gcm` returns the table its capability word selects (`hwGcmSpec`); and for some engine representation `PRep`, every entry of both tables meets its
contract (`ProvOk`), on every CPU reporting FP and Advanced SIMD and for every capability word that
claims only features the CPU has. -/
def AllCpuOk : Prop :=
  StartupOk ∧ TablesOk ∧ publicOk "ossl_prov_aes_hw_gcm" hwGcmSpec ∧ ∃ PRep : ProvRep, ProvOk PRep

end AesGcmDebianAll



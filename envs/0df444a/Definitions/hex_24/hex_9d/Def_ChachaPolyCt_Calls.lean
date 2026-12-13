-- Prove2me | Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
-- name    : ChachaPolyCt_Calls
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:22:23.640357+00:00
-- url     : https://prove2.me/theorems/249d705b-2f3e-583c-b15e-3a5a02878995
-- title:
--   The executable's constant-time contracts: image, shared environment, return sites (CtRun, CtCall)
-- statement:
--   This executable's instance of the generic constant-time contracts of bundle `Arm64v080Ct_Contract` (namespace `Arm64Ct`, whose names `Secrets`, `LowEq`, `CallStop`, `RunTo`, `AbiReturn`, `MemFrame`, `PermKept`, `KernelOk` and the rest are exported here): `CtRun` asks the image loaded (`ImageLoaded`), and `CtCallOut`/`CtCall` ask and keep the shared environment (`EnvOk`, `EnvKept`), take the return addresses of the executable's calls (`returnSites entry`), and never run the driver's `main` before the return (`StaysNested`, `InMain`).
--   - **The image.** `ImageLoaded s`: every byte of every frozen region of `scriptImg` (code and read-only data) has its region's permission and byte, and the 13-word GOT (`gotAddr`, `0x68` bytes) is read-write and holds its file bytes; all readable. `InImage`: the image, `[0x1000000, 0x1012000)`; `InWritableImage`: its two writable segments (GOT and `.data` from `0x100fe10`, `.data` and `.bss` from `0x1010e78`).
--   - **The shared environment.** The executable has no TLS segment, so musl's start code puts the main thread's descriptor (`struct pthread`, 200 bytes) in `builtin_tls` in `.bss` and sets `TPIDR_EL0` to `tpAddr` = `0x1011150` on every run; `errno` (`errnoAddr`, `TPIDR_EL0 - 0xa4`), the `tsd` pointer and the `tsd_used` byte are then fixed `.bss` addresses, like every other static of the C library, BoringSSL and the driver. One set of rules holds for every call, in `CtCallOut`, instead of each family's own: `EnvOk` at entry (the thread pointer is `tpAddr`, the writable segments read-write, and musl's `vmlock` (`vmlockAddr`, 8 bytes of `.bss`) zero: `mmap` with `MAP_FIXED`, `munmap` and `mremap` wait while it is nonzero, and only thread and barrier code and the unlock of a non-private mutex take it) and `EnvKept` at the stop (the thread pointer, every permission and VM metadata of the image, and the bytes of `FrozenStatic` unchanged: the GOT, musl's `libc` structure, `vmlock`, and the thread descriptor except `errno`, `tsd` and `tsd_used`, which no call writes after the start). `StackOk lo need s`: at least `need` bytes from `lo` to `sp`, `sp` at most $2^{48}$, read-write and off the image. Every memory region a contract names by a predicate (the stack, `others`, live blocks, buffers) lies off the image, so a static byte belongs only to the family that names its range; checks/EnvLayout.lean shows these ranges pairwise disjoint.
--   - **Return sites.** `returnSiteTable` lists, for each function entry the contracts are about, the address after every instruction of the executable that calls it: a `bl`, a `b` tail call from another function (returning to that function's callers), or a `blr` through the AEAD method table (computed from the disassembly, the `blr` sites confirmed on runs). `returnSites entry` reads it.
-- source:
--   google-deepmind/code-verification, arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaef/arm64-semantics), the executable's instance of the per-call constant-time contracts (image, environment, return sites)

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_ee.hex_c0.Def_ChachaPolyCt_Elf

/-!
# Relational constant-time contracts for single calls

The mission's goal is upstream's trusted whole-program statement `Arm64.Process.ElfConstantTime`.
Its milestones are statements about single calls inside that program: if two runs enter a
function in states that differ only in secret places, then both reach the return safely, their
constant-time traces agree, and at the return they again differ only in secret places.

The generic vocabulary (secret places `Secrets`, low equivalence `LowEq`, runs `RunTo`, the
contract `Arm64Ct.CtRun` and its call forms, postcondition clauses, the deterministic kernel) is
bundle `Arm64v080Ct_Contract`, namespace `Arm64Ct`; its names are exported here. This file
instantiates it for the mission's executable:

- `ImageLoaded s`: the executable's code and read-only data, and its GOT, are in memory as loaded.
- The shared environment every call is entered in (`EnvOk`) and keeps (`EnvKept`), with the
  executable's fixed static addresses, and `StackOk`.
- `returnSites entry`: the return addresses of the executable's calls to `entry`; `InMain`: the
  driver's `main`.
- `CtRun`, `StaysNested`, `CtCallOut`, `CtCall`: the generic forms with these parameters.
-/

namespace ChachaPolyCt

open Arm64

export Arm64Ct (Secrets stackBelow eraseEvent OsLowEq LowEq Terminated CallStop RunTo InRange IsRw
  IsReadable AbiReturn MemFrame PermKept AtPlacementCall PlacementView KernelOk kernelProgram)

namespace RunTo
export Arm64Ct.RunTo (here step)
end RunTo

namespace Secrets
export Arm64Ct.Secrets (none union Sub memOnly minusMem afterCall regs vlo vhi flags mem mk)
end Secrets

/-! ## The loaded image -/

/-- The executable's GOT (`.got`, the start of its first writable segment): 13 words the code
loads addresses from, written by the static link and never by the program. -/
def gotAddr : BitVec 64 := 0x100fe10#64
def gotOff : Nat := 0xde10
def gotLen : Nat := 0x68

/-- The executable's image is in memory as the loader leaves it: every byte of every frozen
(readable or executable, not writable) region of `scriptImg` (the image `ElfImage.parse scriptElf`
gives, statement `scriptElf_parse`: the code and read-only data) has the region's permission and
byte, and every byte of its GOT is read-write and holds its file byte; all these bytes are
readable (`metaReadable`: not lazily freed). Frozen bytes cannot change during a run. -/
def ImageLoaded (s : State) : Prop :=
  (∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
      s.mem.perm (r.start + BitVec.ofNat 64 i) = some r.perm ∧
      s.mem.metaReadable (r.start + BitVec.ofNat 64 i) = true ∧
      s.mem.read8 (r.start + BitVec.ofNat 64 i) = r.bytes.getD i 0#8) ∧
  ∀ i, i < gotLen →
    s.mem.perm (gotAddr + BitVec.ofNat 64 i) = some Perm.rw ∧
    s.mem.metaReadable (gotAddr + BitVec.ofNat 64 i) = true ∧
    s.mem.read8 (gotAddr + BitVec.ofNat 64 i) = scriptElf.getD (gotOff + i) 0#8

/-- A byte of the executable's GOT. -/
def InGot (a : BitVec 64) : Prop :=
  gotAddr.toNat ≤ a.toNat ∧ a.toNat < gotAddr.toNat + gotLen

/-! ## The shared environment

Every call runs in one process whose static layout is fixed by the executable. Its image occupies
`[0x1000000, 0x1012000)`: read-only data, code, then two writable segments (the GOT and `.data`
from `0x100fe10`, `.data` and `.bss` from `0x1010e78`). The executable has no TLS segment, so musl's
start code places the main thread's descriptor (`struct pthread`, 200 bytes) in `builtin_tls` in
`.bss` and sets the thread pointer `TPIDR_EL0` to its end, `0x1011150`, on every run: `errno`, the
`tsd` pointer and the `tsd_used` byte are at fixed addresses. All the C library's and BoringSSL's
static data, and the driver's globals, are fixed ranges of the image; each family names the ones it
owns.

The rules every call shares (`CtCallOut`):
- `EnvOk`: at entry, the thread pointer is `tpAddr` and the image's writable segments are
  read-write.
- `EnvKept`: at its stop, the thread pointer, every permission and VM metadata of the image, and
  the bytes of the statics no call writes (`FrozenStatic`: the GOT, musl's `libc` structure, the
  thread descriptor except `errno`, `tsd` and `tsd_used`) are unchanged.
- The stack a call may use (`StackOk`) lies below `2^48` and off the image; every other memory a
  contract names by a predicate (`others`, live blocks, buffers) lies off the image too, so that a
  static byte belongs only to the region that names it. -/

/-- The executable's loaded image, `[0x1000000, 0x1012000)` (one contiguous run of pages:
read-only data, code, GOT, `.data` and `.bss`). -/
def InImage (a : BitVec 64) : Prop :=
  InRange 0x1000000#64 0x12000 a

/-- The image's writable segments: the GOT and `.data` (`[0x100fe10, 0x1010000)`), `.data` and
`.bss` (`[0x1010e78, 0x1011e28)`). -/
def InWritableImage (a : BitVec 64) : Prop :=
  InRange 0x100fe10#64 0x1f0 a ∨ InRange 0x1010e78#64 0xfb0 a

/-- The main thread's pointer, `TPIDR_EL0`: the end of its descriptor in `builtin_tls`. -/
def tpAddr : BitVec 64 := 0x1011150#64
/-- The main thread's descriptor, musl's `struct pthread`: the 200 bytes below `tpAddr`. -/
def threadDescAddr : BitVec 64 := 0x1011088#64
/-- `errno` (`__errno_location()` = `TPIDR_EL0 - 0xa4`). -/
def errnoAddr : BitVec 64 := 0x10110ac#64
/-- The descriptor's `tsd` pointer (`TPIDR_EL0 - 88`) and `tsd_used` byte (`TPIDR_EL0 - 150`). -/
def tdTsdAddr : BitVec 64 := 0x10110f8#64
def tdTsdUsedAddr : BitVec 64 := 0x10110ba#64
/-- musl's `struct __libc` (`libc`, 0x68 bytes in `.bss`): `need_locks` at offset 3, `auxv` at 8,
`page_size` at 48. -/
def libcAddr : BitVec 64 := 0x1010f78#64
/-- musl's `vmlock` (`static volatile int vmlock[2]` in `.bss`): `mmap` with `MAP_FIXED`, `munmap` and
`mremap` wait while its first word is nonzero. -/
def vmlockAddr : BitVec 64 := 0x1011e20#64

/-- A byte of `vmlock`. -/
def InVmlock (a : BitVec 64) : Prop :=
  InRange vmlockAddr 8 a

/-- A byte of `errno`. -/
def InErrno (a : BitVec 64) : Prop :=
  InRange errnoAddr 4 a

/-- A byte of the main thread's descriptor. -/
def InThreadDesc (a : BitVec 64) : Prop :=
  InRange threadDescAddr 200 a

/-- The static bytes no call writes after the start: the GOT, musl's `libc` structure (written by
the start code only), `vmlock`, and the thread descriptor except `errno`, `tsd` and `tsd_used`. -/
def FrozenStatic (a : BitVec 64) : Prop :=
  InGot a ∨ InRange libcAddr 0x68 a ∨ InVmlock a ∨
  (InThreadDesc a ∧ ¬ InErrno a ∧ ¬ InRange tdTsdAddr 8 a ∧ ¬ InRange tdTsdUsedAddr 1 a)

/-- The environment every call is entered in: the thread pointer is `tpAddr`, the image's
writable segments are mapped read-write, and `vmlock` is zero. -/
def EnvOk (s : State) : Prop :=
  s.tpidrEl0 = tpAddr ∧ (∀ a, InWritableImage a → IsRw s.mem a) ∧
  ∀ a, InVmlock a → s.mem.read8 a = 0#8

/-- What every call keeps of the environment, from its entry `s₀` to its stop `s`: the thread
pointer, every permission and VM metadata of the image, and the bytes of `FrozenStatic`. -/
def EnvKept (s₀ s : State) : Prop :=
  s.tpidrEl0 = s₀.tpidrEl0 ∧
  (∀ a, InImage a → s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
  ∀ a, FrozenStatic a → s.mem.read8 a = s₀.mem.read8 a

/-- The stack bytes from `lo` up to, not including, the stack pointer `sp` are at least `need`
bytes, below `2^48`, read-write, and off the image. -/
def StackOk (lo : BitVec 64) (need : Nat) (s : State) : Prop :=
  lo.toNat + need ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
  ∀ a, stackBelow lo s.sp a → IsRw s.mem a ∧ ¬ InImage a

/-! ## Return sites

A call's run stops at its first return to the return address `x30` with the entry stack pointer
(`CallStop`). A return address inside the code the call runs would stop it early, so a contract
takes only the return addresses the executable's callers use: the address after each instruction
that calls the function, a `bl` to it, a `b` to it from another function (a tail call, which
returns to that function's callers), or a `blr` through the AEAD method table. The table lists
them per function entry; it is computed from the disassembly of `scriptElf`
(`tools/return_sites.py` in the mission's public repository), and the `blr` sites were confirmed on runs of
the driver. -/

-- RETURN-SITES BEGIN (tools/return_sites.py)
/-- Each function entry the contracts are about, with the return addresses of its calls. -/
def returnSiteTable : List (Nat × List Nat) := [
  -- EVP_aead_chacha20_poly1305 (aeadFnAddr .chacha)
  (0x1003a7c, [0x1001974, 0x1002290, 0x1002380]),
  -- EVP_aead_xchacha20_poly1305 (aeadFnAddr .xchacha)
  (0x1003a88, [0x100197c, 0x10022a0, 0x1002380]),
  -- aead_chacha20_poly1305_sealv (glueSealAddr .chacha)
  (0x1003b04, [0x1005660]),
  -- aead_chacha20_poly1305_openv_detached (glueOpenAddr .chacha)
  (0x1003b34, [0x1005a50, 0x1005cb0]),
  -- aead_xchacha20_poly1305_sealv (glueSealAddr .xchacha)
  (0x1004878, [0x1005660]),
  -- aead_xchacha20_poly1305_openv_detached (glueOpenAddr .xchacha)
  (0x1004950, [0x1005a50, 0x1005cb0]),
  -- CRYPTO_hchacha20 (hchachaAddr)
  (0x1004a18, [0x10048d0, 0x10049a0]),
  -- CRYPTO_chacha_20 (chacha20Addr)
  (0x1004c0c, [0x1003cf8, 0x1003d70, 0x1003e44, 0x1003ec4, 0x1004004, 0x10040b8, 0x1004120, 0x10041ac, 0x1004430, 0x10044ec, 0x100456c, 0x10046a8, 0x100475c, 0x10047f4]),
  -- ERR_get_error (errGetAddr)
  (0x1004d34, [0x1002618]),
  -- ERR_clear_error (errClearAddr)
  (0x1004dd4, [0x1001908]),
  -- ERR_put_error (errPutAddr)
  (0x1004f38, [0x1003acc, 0x1003c24, 0x100483c, 0x100492c, 0x10049f8, 0x1005224, 0x10052cc, 0x10053d0, 0x1005454, 0x10055d4, 0x10056e4, 0x10057dc, 0x1005804, 0x100582c, 0x100598c, 0x1005b7c, 0x1005d34, 0x1005fc4, 0x1006024, 0x10060d4, 0x1006188]),
  -- EVP_AEAD_key_length (aeadQueryAddr 0)
  (0x1005148, [0x1002394]),
  -- EVP_AEAD_nonce_length (aeadQueryAddr 1)
  (0x1005150, [0x10023a4]),
  -- EVP_AEAD_max_overhead (aeadQueryAddr 2)
  (0x1005158, [0x10023b4]),
  -- EVP_AEAD_max_tag_len (aeadQueryAddr 3)
  (0x1005160, [0x10023c4]),
  -- EVP_AEAD_CTX_zero (ctxZeroAddr)
  (0x1005168, [0x1002248]),
  -- EVP_AEAD_CTX_new (ctxNewAddr)
  (0x1005174, [0x1001bcc]),
  -- EVP_AEAD_CTX_init (ctxInitAddr)
  (0x1005248, [0x1001b9c]),
  -- EVP_AEAD_CTX_free (ctxFreeAddr)
  (0x1005304, [0x1002278]),
  -- EVP_AEAD_CTX_cleanup (ctxCleanupAddr)
  (0x1005340, [0x10023d4]),
  -- EVP_AEAD_CTX_init_with_direction (ctxInitDirAddr)
  (0x1005370, [0x1001be4]),
  -- EVP_AEAD_CTX_seal (ctxSealAddr)
  (0x1005408, [0x1002d50]),
  -- EVP_AEAD_CTX_sealv (ctxSealvAddr)
  (0x10054d8, [0x1003390, 0x1005490, 0x100572c]),
  -- EVP_AEAD_CTX_seal_scatter (ctxSealScatterAddr)
  (0x1005688, [0x1002820]),
  -- EVP_AEAD_CTX_open (ctxOpenAddr)
  (0x100578c, [0x1002d7c]),
  -- EVP_AEAD_CTX_openv_detached (ctxOpenvDetachedAddr)
  (0x10058dc, [0x10033f8, 0x1005898, 0x1005db0]),
  -- EVP_AEAD_CTX_openv (ctxOpenvAddr)
  (0x1005a84, [0x10033d4, 0x1005858]),
  -- EVP_AEAD_CTX_open_gather (ctxOpenGatherAddr)
  (0x1005d54, [0x100256c]),
  -- EVP_AEAD_CTX_aead (ctxAeadAddr)
  (0x1005f88, [0x1002284]),
  -- EVP_AEAD_CTX_get_iv (ctxGetIvAddr)
  (0x1005f90, [0x10022c8]),
  -- EVP_AEAD_CTX_tag_len (ctxTagLenAddr)
  (0x1005fd0, [0x1002924]),
  -- OPENSSL_malloc (osslMallocAddr)
  (0x1006120, [0x1002408, 0x100244c, 0x1002498, 0x10024e0, 0x1002528, 0x10026a4, 0x10026e8, 0x1002730, 0x1002770, 0x10027d4, 0x1002c18, 0x1002c5c, 0x1002cb8, 0x1002d0c, 0x100315c, 0x10031a8, 0x10031ec, 0x1003240, 0x1003284, 0x10032dc, 0x1003308, 0x1003354, 0x1003854, 0x10038bc, 0x10051a0, 0x10060e4]),
  -- OPENSSL_free (osslFreeAddr)
  (0x1006198, [0x1001bf4, 0x1001c00, 0x1002278, 0x10023dc, 0x10025f0, 0x10025f8, 0x1002600, 0x1002608, 0x10028c8, 0x10028d8, 0x10028e0, 0x10028e8, 0x10028f0, 0x10028f8, 0x1002e04, 0x1002e0c, 0x1002e14, 0x1002e1c, 0x1003528, 0x1003540, 0x1003558, 0x1003570, 0x1003580, 0x1003588, 0x1003590, 0x1005230, 0x1005d48, 0x1005e50, 0x100609c]),
  -- CRYPTO_memcmp (cryptoMemcmpAddr)
  (0x10061ec, [0x100481c]),
  -- CRYPTO_poly1305_init (polyInitAddr)
  (0x100621c, [0x1003d7c, 0x100443c]),
  -- CRYPTO_poly1305_update (polyUpdateAddr)
  (0x100629c, [0x1003d94, 0x1003dc8, 0x1003e54, 0x1003ed4, 0x1004014, 0x1004130, 0x10041bc, 0x1004254, 0x1004268, 0x100427c, 0x1004454, 0x1004488, 0x10044d4, 0x1004554, 0x1004690, 0x1004740, 0x10047dc]),
  -- CRYPTO_poly1305_finish (polyFinishAddr)
  (0x100658c, [0x1004288]),
  -- chacha20_poly1305_seal (kernelSealAddr)
  (0x1006a40, [0x10040ec]),
  -- chacha20_poly1305_open (kernelOpenAddr)
  (0x1007bc0, [0x10043f8]),
  -- ChaCha20_ctr32_nohw (ctr32NohwAddr)
  (0x1008fe0, [0x1004cb4, 0x1004cdc]),
  -- ChaCha20_ctr32_neon (ctr32NeonAddr)
  (0x1009360, [0x1004cbc, 0x1004d18]),
  -- exit (exitAddr)
  (0x100b1b8, [0x1002974, 0x100297c, 0x1002df4, 0x1002e2c, 0x1003224, 0x10032ec, 0x100388c, 0x10038a8, 0x10038d0, 0x1003a7c, 0x100adb0]),
  -- calloc (callocAddr)
  (0x100b238, [0x1004d9c, 0x1004f14, 0x1004ff0, 0x10067f0]),
  -- free (freeAddr)
  (0x100b318, [0x1001bf4, 0x1001c00, 0x1002278, 0x10023dc, 0x10025f0, 0x10025f8, 0x1002600, 0x1002608, 0x10028c8, 0x10028d8, 0x10028e0, 0x10028e8, 0x10028f0, 0x10028f8, 0x1002e04, 0x1002e0c, 0x1002e14, 0x1002e1c, 0x100312c, 0x100313c, 0x1003528, 0x1003540, 0x1003558, 0x1003570, 0x1003580, 0x1003588, 0x1003590, 0x1003598, 0x10035a0, 0x1003a48, 0x1003a74, 0x1004d80, 0x1004df8, 0x1004e08, 0x1004e18, 0x1004e28, 0x1004e38, 0x1004e48, 0x1004e58, 0x1004e68, 0x1004e78, 0x1004e88, 0x1004e98, 0x1004ea8, 0x1004eb8, 0x1004ec8, 0x1004ed8, 0x1004ee8, 0x1004ef8, 0x1004fb8, 0x1005034, 0x1005044, 0x1005054, 0x1005064, 0x1005074, 0x1005084, 0x1005094, 0x10050a4, 0x10050b4, 0x10050c4, 0x10050d4, 0x10050e4, 0x10050f4, 0x1005104, 0x1005114, 0x1005124, 0x1005134, 0x1005230, 0x1005d48, 0x1005e50, 0x100609c, 0x1006810]),
  -- default_malloc (mallocAddr)
  (0x100b31c, [0x1006160, 0x100b25c]),
  -- realloc (reallocAddr)
  (0x100cd20, [0x1001b14, 0x10039e8]),
  -- memcpy (memcpyAddr)
  (0x100d670, [0x1003ca4, 0x1004064, 0x1004160, 0x10041f4, 0x100438c, 0x10043dc, 0x10046f8, 0x1004790, 0x1005f28, 0x1005f58, 0x100af0c, 0x100bbd0, 0x100cfa8]),
  -- memset (memsetAddr)
  (0x100d800, [0x1002248, 0x1004d9c, 0x1004f14, 0x1004ff0, 0x10051b4, 0x10054bc, 0x1005600, 0x1005618, 0x1005758, 0x100576c, 0x10058bc, 0x10059b8, 0x1005bac, 0x1005dc8, 0x10061dc, 0x1006530, 0x10067f0, 0x100ab88, 0x100b294]),
  -- memmove (memmoveAddr)
  (0x100d904, [0x1003ca4, 0x1004064, 0x1004160, 0x10041f4, 0x100438c, 0x10043dc, 0x10046f8, 0x1004790, 0x1005f28, 0x1005f58]),
  -- strcmp (strcmpAddr)
  (0x100da2c, [0x10018ec, 0x1001900, 0x100ecec, 0x100ed58]),
  -- strncmp (strncmpAddr)
  (0x100da54, [0x100176c, 0x1001784, 0x100179c, 0x10017b4, 0x10017cc, 0x10017e4, 0x10017fc, 0x1001814, 0x100182c, 0x1001844, 0x100185c, 0x1001874, 0x100188c, 0x10018a4, 0x10018bc, 0x10018d8]),
  -- __pthread_getspecific (getSpecificAddr)
  (0x100dc48, [0x1006704, 0x10067a8]),
  -- __pthread_key_create (keyCreateAddr)
  (0x100dc5c, [0x1006740]),
  -- __pthread_mutex_lock (mutexLockAddr)
  (0x100dd14, [0x10067bc, 0x100685c]),
  -- __pthread_mutex_unlock (mutexUnlockAddr)
  (0x100e308, [0x10067d8, 0x1006894]),
  -- __pthread_once (pthreadOnceAddr)
  (0x100e630, [0x10066e8, 0x100678c]),
  -- pthread_setspecific (setSpecificAddr)
  (0x100e918, [0x1006804]),
  -- read (readAddr)
  (0x100ed88, [0x100242c, 0x1002470, 0x10024bc, 0x1002500, 0x10026c8, 0x100270c, 0x1002750, 0x1002794, 0x1002c3c, 0x1002c80, 0x1002cdc, 0x1003180, 0x100320c, 0x10032a4, 0x100332c, 0x1003874]),
  -- write (writeAddr)
  (0x100edbc, [0x10022fc, 0x1002598, 0x10025cc, 0x1002638, 0x1002670, 0x100284c, 0x100287c, 0x10028ac, 0x1002da8, 0x1002ddc, 0x1003424, 0x100346c, 0x10034ec, 0x10035c4, 0x10036f4, 0x1003748])]
-- RETURN-SITES END

/-- The return addresses of the calls to `entry` in the executable (`returnSiteTable`; none for
an address that is not a listed function entry). -/
def returnSites (entry : BitVec 64) : List (BitVec 64) :=
  ((returnSiteTable.find? (fun e => e.1 = entry.toNat)).map
    (fun e => e.2.map (BitVec.ofNat 64))).getD []

/-- The driver's `main` (`[0x1001704, 0x100297c)`, from the executable's symbol table before it
was stripped). -/
def InMain (pc : BitVec 64) : Prop :=
  0x1001704 ≤ pc.toNat ∧ pc.toNat < 0x100297c

/-- `Arm64Ct.StaysNested` with the driver's `main` as the code a callee never runs. -/
def StaysNested (prog : Program) (t : State) : Prop :=
  Arm64Ct.StaysNested InMain prog t

/-- The contract `Arm64Ct.CtRun` for this executable: both runs start (and stop) with its image
loaded (`ImageLoaded`). -/
def CtRun (prog : Program) (entry : BitVec 64) (stop : State → State → Prop) {P W : Type}
    (Pre : P → State → Prop) (secIn : P → Secrets) (secOut : P → W → State → State → Secrets)
    (Post : P → W → State → State → Prop) : Prop :=
  Arm64Ct.CtRun ImageLoaded prog entry stop Pre secIn secOut Post

/-- `Arm64Ct.CtCallOut` for this executable: the image loaded (`ImageLoaded`), entered in the
shared environment (`EnvOk`) from one of the executable's calls to `entry` (`returnSites entry`),
keeping the shared environment (`EnvKept`), and never running the driver's `main` before the
return. -/
def CtCallOut (prog : Program) (entry : BitVec 64) {P W : Type}
    (Pre : P → State → Prop) (secIn : P → Secrets) (secOut : P → W → State → State → Secrets)
    (Post : P → W → State → State → Prop) : Prop :=
  Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept (returnSites entry) InMain prog entry
    Pre secIn secOut Post

/-- `CtCallOut` without a public output. -/
def CtCall (prog : Program) (entry : BitVec 64) {P : Type}
    (Pre : P → State → Prop) (secIn : P → Secrets) (secOut : P → State → State → Secrets)
    (Post : P → State → State → Prop) : Prop :=
  Arm64Ct.CtCall ImageLoaded EnvOk EnvKept (returnSites entry) InMain prog entry
    Pre secIn secOut Post

end ChachaPolyCt



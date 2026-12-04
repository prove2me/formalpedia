-- Prove2me | Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
-- name    : ChachaPolyBoringssl_AeadSpecV2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T14:50:04.152076+00:00
-- url     : https://prove2.me/theorems/2ee4e36a-7c4a-58a2-ab23-0bcb6fc382e7
-- title:
--   Contracts of BoringSSL's ChaCha20-Poly1305 EVP_AEAD API on AArch64
-- statement:
--   The hypotheses, judgments, state representations and contracts of the mission (second edition of bundle `ChachaPolyBoringssl_AeadSpec`, whose threads interface had no source for new keys), on the semantics with CPU features (`Arm64.V2.Step Arm64.V2.isa cpu`), for the library `bsslAeadLib` (bundle `ChachaPolyBoringssl_AeadPlacedObj`) and the reference functions of RFC 8439 and draft-irtf-cfrg-xchacha-03 (bundles `ChachaPolyBoringssl_Rfc8439`, `ChachaPolyBoringssl_XChacha`).
--   - **Environment.** `LibEnv`: a placement `pl`, the C library's allocator `A` (`Arm64.Allocator`), its threads interface `T` (`Libc.PthreadKeys`: a `Libc.Pthread` with `keyFree`, the capacity to create one more thread-specific data key), the address `ea` of the calling thread's `errno`, and a flag `reliable`, whether the C library is taken to be reliable. `EnvOk cpu env externs`: the CPU reports FP and Advanced SIMD (`CpuOk`); `lib.Placeable env.pl`; `Link.PlacedLib.LinkOk`; the weak references `OPENSSL_memory_alloc`, `OPENSSL_memory_free` undefined (their GOT slots hold 0, `weakGot`); `T.mutexBytes = 40` (musl); `HooksOk`: `memset` and `memmove` meet DeepMind's musl contracts (`memmove` as a copy between disjoint buffers, from owned or read-only memory, and within one buffer), `malloc`, `calloc`, `free`, `__errno_location` meet bundle `Libc_Malloc`'s contracts for `A` and `ea`, `pthread_once` meets `Libc.onceSpec` on the library's own `pthread_once_t` and routine `thread_local_init` with that routine's effect (`onceHookSpec env`, `onceP env` to `onceQ env`: from the two cells and `T.keyFree`, the key created with destructor `thread_local_destructor` and `g_thread_local_key_created = 1`, or, only when `env.reliable` is false, the flag 0 and `T.keyFree` kept), `pthread_key_create` meets bundle `Libc_PthreadKeys`'s `keyCreateFreeSpec` (it takes `T.keyFree` and gives it back on failure), and the other four `pthread_*` functions meet bundle `Libc_Pthread`'s contracts for `T`; and, when `env.reliable` is true, `ReliableHooks`: `malloc` and `calloc` also meet the no-fail contracts `mallocNoFailSpec`, `callocNoFailSpec` (a nonzero size, for `calloc` a nonzero product below $2^{64}$, never gives `NULL`), and `pthread_key_create`, `pthread_setspecific`, `pthread_mutex_lock` the contracts `keyCreateFreeNoFailSpec`, `setSpecificNoFailSpec`, `mutexLockNoFailSpec` (they return 0). `abort` has no contract.
--   - **Judgments.** `codeOk entry spec`: for every CPU, environment and hooks with `EnvOk`, `Arm64.V2.subroutine_ok` holds at `entry env.pl` for `spec cpu env` with the library's read-only data objects and the weak GOT slots lent and handed back unchanged (`withData`), and every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`). `codeOkAll` is the same without the address bound. `internalOk`/`internalOkAll` add that the name is a symbol of the text block, `publicOk`/`publicOkAll` that it is also exported. Since every judgment quantifies over environments with `reliable` true and false, each states its contract both under any C library meeting the shared contracts and, without the branches only a failing C library reaches (each carries `env.reliable = false`), under a reliable one.
--   - **Errors.** `errPack l r` $= l \cdot 2^{24} + r$ (`ERR_PACK`) and the codes the library pushes (`eBadDecrypt`, `eBufferTooSmall`, `eOutputAliasesInput`, `eTooLarge`, `eUnsupportedKeySize`, `eUnsupportedNonceSize`, `eUnsupportedTagSize`, `eShouldNotHaveBeenCalled`, `eOverflow`, `eMallocFailure`). `errPush q c`: the queue with `c` appended, keeping the 15 most recent. `ErrQ` $=$ `Option (List (BitVec 32))`, the calling thread's error state: `none` while the thread has none, `some q` once it exists, holding the queue `q`, oldest first. `Pushed rel s c s'`: with a state `some q`, `s' = some (errPush q c)`; with `none`, a state holding just `c` was created (`s' = some [c]`), or, only when `rel` is false, the error was dropped and `s' = none`. `Looked rel s s'` (for `ERR_get_error` and `ERR_clear_error`, which look the state up without pushing): an existing state is kept; with `none`, an empty state was created (`some []`), or, only when `rel` is false, there is still none.
--   - **Library state.** `LibRep`: a representation `Rep env s` of what the library keeps for the calling thread, `s : ErrQ` its error state; `libState Rep env s` adds the allocator's pool and the thread's `errno` cell; `libStateAfter Rep env P` is `libState Rep env s'` for some `s'` with `P s'`, and `libPushed Rep env s c` is `libStateAfter Rep env (Pushed env.reliable s c)`. `repC`, a concrete one: the five `.bss` objects of `thread_pthread.cc` (once flag, key, key-created flag, destructor table, lock) in one of three phases (`tlState`: fresh, with `T.keyFree`; no key, only when `env.reliable` is false, with `T.keyFree`; key with the thread's value), with the thread's error slot `NULL` for `none` and, for `some q`, pointing to a 400-byte `ERR_STATE` (a ring of 16 entries, `top`, `bottom`, `to_free`) whose ring holds `q` (`ErrBytesOk`, `ringQueue`). `InitOk Rep`: the load image of the writable data objects with `T.keyFree` is `Rep env none` for every environment.
--   - **Contexts and buffers.** `CtxOk pl k key tl c`: the 576 bytes of an `EVP_AEAD_CTX` initialised for `k` (`Kind.chacha`, `Kind.xchacha`): the method table's address, the 32-byte key at offset 8, the tag length $1 \le tl \le 16$ at offset 568. `IoBuf`: an input and an output region, in place, separate (the input owned or read-only) or overlapping inside one buffer (`IoMode.overlap`, refused with `CIPHER_R_OUTPUT_ALIASES_INPUT`). `ArgAt`: where an argument the call only reads (the AD, the nonce) lies: in a region of its own, owned or read-only (`own ro`), or `inside` memory the call also writes. `argPre at s0 rs a bs`: for `own ro` the bytes `bs` at `a`; for `inside`, `ReadInside s0 a bs rs`: the entry memory holds `bs` at `a` and each of those bytes lies in one of the regions `rs`, which other clauses of the precondition own. `argPost`: the bytes given back for `own ro`, nothing for `inside`. `AadChunk` (where it lies, `at_`, its address and bytes), `iovecsPre`, `aadPre s0 rs`, `aadPost`, `arraysPre`: the `CRYPTO_IOVEC` and `CRYPTO_IVEC` arrays and their buffers; `outRegions` the iovecs' output regions; `VecG.InsideShape`: when the nonce or an AAD chunk lies `inside`, there are one iovec and one AAD chunk; `VecG.SealInsideShape`, for the seal glue: when an argument lies `inside` or with `in2Inside`, one AAD chunk and one or two iovecs, and `VecG.sealRegions` the regions such an argument may lie in (the first iovec's output, extended over `out_tag` when there is one iovec and `out_tag` directly follows its output (the layout `EVP_AEAD_CTX_seal` passes)); `VecG.iovecsPreAt`/`iovecsPostAt`: the iovecs of a seal, the second of two taking its input from inside the first one's output when `in2Inside`. `opensslBlock`: an `OPENSSL_malloc` block (a `malloc` block 8 bytes earlier, its first 8 bytes the length).
--   - **Contracts.** ChaCha20: `ctr32Spec`, `chacha20Spec` (the key may lie inside the data buffers, `ChachaG.keyRegions`: inside a separate input always, inside written memory only when the 32-bit counter does not wrap; `chacha20Spec`'s nonce anywhere inside them), `hchachaSpec`; Poly1305: `PolyRep`, `polyInitSpec`, `polyUpdateSpec`, `polyFinishSpec`; `memcmpSpec`; the kernels: `hashAdSpec` (a register contract at `hashAdAddr`, 320 bytes before `chacha20_poly1305_seal`), `kernelSealSpec`, `kernelOpenSpec` (an output region of at least `len` bytes, the AD on its own or inside it); the thread-local and error layer: `tliSpec`, `getTlSpec`, `setTlSpec`, `putErrorSpec`, `getErrorSpec`, `clearErrorSpec`, `opensslMallocSpec`, `opensslFreeSpec`; the glue: `gSealvSpec`, `gOpenvSpec`, `xSealvSpec`, `xOpenvSpec` (the nonce and AAD inside the iovec outputs, or for seal `out_tag`, admitted for one iovec and one AAD chunk), with the error order of each AEAD (`sealErr`, `openErr`); the public API: `getAeadSpec`, `aeadQuerySpec`, `ctxZeroSpec`, `ctxInitSpec`, `ctxCleanupSpec`, `ctxNewSpec`, `ctxFreeSpec`, `ctxAeadSpec`, `ctxGetIvSpec`, `ctxTagLenSpec`, `ctxSealSpec`, `ctxOpenSpec` (the nonce and AD on their own or inside the output region), `ctxSealScatterSpec`, `ctxOpenGatherSpec`, `ctxSealvSpec`, `ctxOpenvDetachedSpec`, `ctxOpenvSpec` (for these last five the list of regions for `inside` is empty, so `inside` holds there only of an empty argument). Each owns its stack frame, `fr` of the function's name, read off the code. The failure conditions are named: `ctxSealErr`, `ctxOpenErr`, `ctxScatterErr`, `ctxGatherErr`, `ctxSealvErr`, `ctxOpenvDetErr`, `ctxOpenvErr`, `gOpenvFails`, `xOpenvFails`. Ending the process for lack of memory is admitted in every case by `setTlSpec`, `opensslMallocSpec` and `ctxNewSpec` (`Spec.allowOom`), and elsewhere only on a path that allocates (`Spec.allowOomWhen`): by `putErrorSpec`, `getErrorSpec`, `clearErrorSpec` and `ctxGetIvSpec` when the error state is `none`; by the glue, `ctxInitSpec`, `ctxTagLenSpec` and the seal and open family when the error state is `none` and the call fails; and by `ctxOpenvSpec` also when it copies the iovec array to the heap (`OpenvAllocates`: more than 16 iovecs, none overlapping). The other contracts do not admit it.
--   - **Goal.** `ApiOk k Rep`: the 23 public functions of `k` meet their contracts for `Rep` (the seal and open family with the address bound, the others at any address). `NonVacuous`: some CPU, environment with `reliable` true and hooks satisfy `EnvOk` (so `ReliableHooks` too) and `LibcWorks` (allocation, key creation, `setspecific` and locking can succeed). `GoalOk` $=$ `NonVacuous` $\wedge\ \exists$ `Rep`, `InitOk Rep` $\wedge$ `ApiOk .chacha Rep` $\wedge$ `ApiOk .xchacha Rep` (one representation for both AEADs).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (the EVP_AEAD API), include/openssl/err.h, crypto/cipher/e_chacha20poly1305.cc, crypto/cipher/aead.cc, crypto/chacha/chacha.cc, crypto/err/err.cc, crypto/mem.cc, crypto/thread_pthread.cc

import Definitions.hex_81.hex_20.Def_ChachaPolyBoringssl_AeadPlacedObj
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_94.hex_f0.Def_Arm64V2_Hoare
import Definitions.hex_3c.hex_e2.Def_Libc_Malloc
import Definitions.hex_3f.hex_42.Def_Libc_PthreadKeys
import Definitions.hex_32.hex_f0.Def_Link_LinkOk
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr

/-!
# Contracts of BoringSSL's ChaCha20-Poly1305 `EVP_AEAD` API on AArch64

The library is `bsslAeadLib` (bundle `ChachaPolyBoringssl_AeadPlacedObj`): the objects of BoringSSL's
libcrypto at commit 18d1ab4f (our AArch64 build) that a static link of the public ChaCha20-Poly1305
and XChaCha20-Poly1305 `EVP_AEAD` functions keeps, linked into one text block. The semantics is
`Arm64.V2.Step Arm64.V2.isa cpu` (bundles `Arm64V2_*`) on any CPU reporting FP and Advanced SIMD.

Every judgment quantifies over the CPU, over the placements of the library (`Placeable`, laid out as a
real link lays it out: `Link.PlacedLib.LinkOk`, the two weak references `OPENSSL_memory_alloc` and
`OPENSSL_memory_free` left undefined, as in the default build), over the C library's allocator
(`Arm64.Allocator`), POSIX threads interface (`Libc.PthreadKeys`, with musl's 40-byte `pthread_mutex_t`)
and `errno` address, and over the hooks that call, for each C library function the code calls,
a function meeting the shared contract of bundles `Musl_ExternHooks`, `Libc_Malloc`, `Libc_Pthread`,
`Libc_PthreadKeys`.
`abort` has no contract: the contracts forbid every outcome but a normal return (and, where they say
so, the end of the process for lack of memory), so no proof can reach it. The contracts of the
functions whose behaviour depends on where their buffers lie are stated with `UserSpace.Spec.within`
(the bytes the precondition owns or reads lie below `2^48`): the seal and open family, the glue and
the assembly kernels; the others hold at any address.

The environment says whether the C library is reliable (`LibEnv.reliable`): then the hooks also meet the
shared no-fail contracts (`malloc` and `calloc` never return `NULL`, `pthread_key_create`,
`pthread_setspecific` and `pthread_mutex_lock` never fail), and the contracts exclude every branch that
only a failing C library reaches. Every judgment quantifies over both kinds of environment.

The reference functions are those of the bundles `ChachaPolyBoringssl_Rfc8439` (RFC 8439) and
`ChachaPolyBoringssl_XChacha` (draft-irtf-cfrg-xchacha-03).
-/

namespace ChachaPolyBoringsslV2

open Arm64 Arm64.Obj ChachaPolyBoringssl

/-! ## Bytes -/

/-- The `n` least significant bytes of `v`, little-endian. -/
def leN (n v : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (v / 256 ^ i)

/-- The bytes `bs` read as a little-endian natural number. -/
def leVal (bs : List (BitVec 8)) : Nat :=
  bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- `n` zero bytes. -/
def zeros (n : Nat) : List (BitVec 8) := List.replicate n 0#8

/-- The bytes `bs` at `a`, owned (`ro = false`) or read-only (`ro = true`). -/
def bytesIn (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if ro then a ↦ᵣ bs else a ↦ₛ bs

/-- The 8-byte words `vs` at `a`, owned: the arguments a caller passes on the stack. -/
def wordsAt (a : BitVec 64) (vs : List (BitVec 64)) : SepProp :=
  a ↦ₛ vs.flatMap fun v => leN 8 v.toNat

/-! ## The library, its data and the link -/

/-- The library. -/
abbrev lib : PlacedLib := bsslAeadLib

/-- The symbol of the `EVP_AEAD` method table of ChaCha20-Poly1305. -/
def chachaTableSym : String := "_ZL22aead_chacha20_poly1305 [crypto_cipher_e_chacha20poly1305_cc]"
/-- The symbol of the `EVP_AEAD` method table of XChaCha20-Poly1305. -/
def xchachaTableSym : String := "_ZL23aead_xchacha20_poly1305 [crypto_cipher_e_chacha20poly1305_cc]"

/-- The two AEADs of the library. -/
inductive Kind where
  | chacha
  | xchacha
  deriving DecidableEq, Repr

/-- The address of the method table of `k` under `pl`. -/
def Kind.table (k : Kind) (pl : Placement) : BitVec 64 :=
  match k with
  | .chacha => pl.ρ chachaTableSym
  | .xchacha => pl.ρ xchachaTableSym

/-- The nonce length of `k`: 12 for ChaCha20-Poly1305 (RFC 8439), 24 for XChaCha20-Poly1305. -/
def Kind.nonceLen : Kind → Nat
  | .chacha => 12
  | .xchacha => 24

/-- Encryption of `k`: the ciphertext and the 16-byte tag. -/
def Kind.encrypt (k : Kind) (key nonce aad pt : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  match k with
  | .chacha => aeadEncrypt key nonce aad pt
  | .xchacha => xaeadEncrypt key nonce aad pt

/-- The 16-byte tag of `k` over the AAD and the ciphertext. -/
def Kind.tag (k : Kind) (key nonce aad ct : List (BitVec 8)) : List (BitVec 8) :=
  match k with
  | .chacha => aeadTag key nonce aad ct
  | .xchacha => aeadTag (xSubkey key nonce) (xNonce nonce) aad ct

/-- The keystream XOR of `k` (decryption of the ciphertext, encryption of the plaintext). -/
def Kind.stream (k : Kind) (key nonce x : List (BitVec 8)) : List (BitVec 8) :=
  match k with
  | .chacha => chacha20Encrypt key 1#32 nonce x
  | .xchacha => chacha20Encrypt (xSubkey key nonce) 1#32 (xNonce nonce) x

/-- The library's read-only data objects in their initial state under `pl`, read-only. -/
def roData (pl : Placement) : SepProp :=
  sepAll ((lib.data.filter (·.readOnly)).map fun d => pl.ρ d.sym ↦ᵣ lib.patchedData pl d)

/-- The GOT slots of the two weak references, which a static link without them leaves holding 0. -/
def weakGot (pl : Placement) : SepProp :=
  (pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗ (pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8)

/-- `spec` with the read-only data objects and the weak GOT slots lent to the call. -/
def withData {α : Type} (pl : Placement) (spec : Spec α) : Spec α :=
  { spec with
    pre := fun x s0 => spec.pre x s0 ∗ roData pl ∗ weakGot pl
    post := fun x s0 sf => spec.post x s0 sf ∗ roData pl ∗ weakGot pl }

/-- `n` bytes of stack below the entry `sp`, owned: `stackFrame`. -/
abbrev frame (s0 : State) (n : Nat) : SepProp := stackFrame s0 n

/-! ### The writable data objects (`.bss` of `crypto/thread_pthread.cc`) -/

/-- `g_thread_local_init_once` (`pthread_once_t`, 4 bytes). -/
def onceSym : String := "_ZN4bsslL24g_thread_local_init_onceE [crypto_thread_pthread_cc]"
/-- `g_thread_local_key_created` (`int`). -/
def keyCreatedSym : String := "_ZN4bsslL26g_thread_local_key_createdE [crypto_thread_pthread_cc]"
/-- `g_thread_local_key` (`pthread_key_t`, 4 bytes). -/
def keySym : String := "_ZN4bsslL18g_thread_local_keyE [crypto_thread_pthread_cc]"
/-- `g_destructors` (five function pointers). -/
def destructorsSym : String := "_ZN4bsslL13g_destructorsE [crypto_thread_pthread_cc]"
/-- `g_destructors_lock` (`pthread_mutex_t`, 40 bytes on musl). -/
def lockSym : String := "_ZN4bsslL18g_destructors_lockE [crypto_thread_pthread_cc]"

/-- The library's writable data objects in their load-image state (all zero) under `pl`. -/
def bssInit (pl : Placement) : SepProp :=
  sepAll ((lib.data.filter (!·.readOnly)).map fun d => pl.ρ d.sym ↦ₛ lib.patchedData pl d)

/-- The address of block symbol `s` under `pl`. -/
def addr (pl : Placement) (s : String) : BitVec 64 := lib.fnAddr pl s

/-- `thread_local_init` (`crypto/thread_pthread.cc`), the routine `CRYPTO_get_thread_local` and
`CRYPTO_set_thread_local` run once through `pthread_once`. -/
def tliSym : String := "_ZN4bsslL17thread_local_initEv [crypto_thread_pthread_cc]"
/-- `thread_local_destructor`, the destructor of the thread-local key. -/
def tldSym : String := "_ZN4bsslL23thread_local_destructorEPv [crypto_thread_pthread_cc]"
/-- `err_state_free` (`crypto/err/err.cc`), the destructor of the error state. -/
def errFreeSym : String := "_ZL14err_state_freePv [crypto_err_err_cc]"

/-- `CRYPTO_hchacha20` (`bssl::`). -/
def hchachaSym : String := "_ZN4bssl16CRYPTO_hchacha20EPhPKhS2_"
/-- `CRYPTO_get_thread_local` (`bssl::`). -/
def getTlSym : String := "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE"
/-- `CRYPTO_set_thread_local` (`bssl::`). -/
def setTlSym : String := "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E"
/-- The static `chacha20_poly1305_sealv` of `e_chacha20poly1305.cc`. -/
def glueSealvSym : String :=
  "_ZL23chacha20_poly1305_sealvPKhN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS2_IhLm18446744073709551615EEEPmNS2_IS_Lm18446744073709551615EEENS2_IK14crypto_ivec_stLm18446744073709551615EEEm [crypto_cipher_e_chacha20poly1305_cc]"
/-- The static `chacha20_poly1305_openv_detached` of `e_chacha20poly1305.cc`. -/
def glueOpenvSym : String :=
  "_ZL32chacha20_poly1305_openv_detachedPKhN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS2_IS_Lm18446744073709551615EEES6_NS2_IK14crypto_ivec_stLm18446744073709551615EEEm [crypto_cipher_e_chacha20poly1305_cc]"
/-- The method `aead_xchacha20_poly1305_sealv`. -/
def xSealvSym : String :=
  "_ZL29aead_xchacha20_poly1305_sealvPK15evp_aead_ctx_stN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS3_IhLm18446744073709551615EEEPmNS3_IKhLm18446744073709551615EEENS3_IK14crypto_ivec_stLm18446744073709551615EEE [crypto_cipher_e_chacha20poly1305_cc]"
/-- The method `aead_xchacha20_poly1305_openv_detached`. -/
def xOpenvSym : String :=
  "_ZL38aead_xchacha20_poly1305_openv_detachedPK15evp_aead_ctx_stN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS3_IKhLm18446744073709551615EEES8_NS3_IK14crypto_ivec_stLm18446744073709551615EEE [crypto_cipher_e_chacha20poly1305_cc]"

/-! ## The environment -/

/-- What the contracts are stated over, besides the CPU: the placement, the C library's allocator,
its threads interface, the address of the calling thread's `errno`, and whether the C library is
taken to be reliable (its allocation, key-creation, thread-specific-data and locking calls never
fail; `ReliableHooks`). -/
structure LibEnv where
  pl : Placement
  A : Arm64.Allocator
  T : Libc.PthreadKeys
  ea : BitVec 64
  reliable : Bool

/-- The CPU reports FP and Advanced SIMD (`AT_HWCAP` bits 0 and 1), the only capabilities the code's
instructions need. -/
def CpuOk (cpu : V2.Cpu) : Prop :=
  cpu.has V2.Hwcap.FP = true ∧ cpu.has V2.Hwcap.ASIMD = true

/-- What `thread_local_init` needs: the cells `g_thread_local_key_created` and `g_thread_local_key`, and
the C library's capacity for one more thread-specific data key. -/
def onceP (env : LibEnv) : SepProp :=
  memRegion (env.pl.ρ keyCreatedSym) 4 ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree

/-- What `thread_local_init` leaves: either `g_thread_local_key_created = 1` and a key `k` in
`g_thread_local_key` created with destructor `thread_local_destructor` and the value `NULL` for the
calling thread, or, only when the C library is not reliable (the key could not be created),
`g_thread_local_key_created = 0`, the key cell unspecified and the capacity for a key still there. -/
def onceQ (env : LibEnv) : SepProp :=
  let pl := env.pl
  ∃∗ ok : Bool,
    if ok then
      (pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        ∃∗ k : BitVec 32, (pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr pl tldSym) 0#64
    else ⌜env.reliable = false⌝ ∗ (pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (pl.ρ keySym) 4 ∗ env.T.keyFree

/-- `Libc.onceSpec env.T.toPthread P Q` on the calls the library makes: `o = g_thread_local_init_once` and the
routine `thread_local_init`, `P = onceP`, `Q = onceQ env`. -/
def onceHookSpec (env : LibEnv) : Spec (BitVec 64 × BitVec 64 × Bool) :=
  let pl := env.pl
  let s := Libc.onceSpec env.T.toPthread (onceP env) (onceQ env)
  { s with pre := fun g s0 => ⌜g.1 = pl.ρ onceSym ∧ g.2.1 = addr pl tliSym⌝ ∗ s.pre g s0 }

/-- The hooks `externs` call functions meeting the shared contracts, for the allocator, threads
interface and `errno` of `env`: `memset` (`cryptoMemsetSpec`); `memmove` (as a copy between disjoint
buffers, from owned or read-only memory, and within one buffer: `cryptoMemcpySpec`,
`cryptoMemcpyROSpec`, `cryptoMemmoveSpec`); `malloc`, `calloc`, `free`, `__errno_location`
(`Libc_Malloc`); `pthread_once` on the library's own `pthread_once_t` and routine (`onceHookSpec`),
`pthread_key_create` (`Libc_PthreadKeys`), `pthread_getspecific`, `pthread_setspecific`,
`pthread_mutex_lock`, `pthread_mutex_unlock` (`Libc_Pthread`). -/
def HooksOk (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  HookSat externs "memset" VerifiedLibraries.Musl.cryptoMemsetSpec ∧
  HookSat externs "memmove" VerifiedLibraries.Musl.cryptoMemcpySpec ∧
  HookSat externs "memmove" VerifiedLibraries.Musl.cryptoMemcpyROSpec ∧
  HookSat externs "memmove" VerifiedLibraries.Musl.cryptoMemmoveSpec ∧
  HookSat externs "malloc" (Libc.mallocSpec env.A env.ea) ∧
  HookSat externs "calloc" (Libc.callocSpec env.A env.ea) ∧
  HookSat externs "free" (Libc.freeSpec env.A) ∧
  HookSat externs "__errno_location" (Libc.errnoLocationSpec env.ea) ∧
  HookSat externs "pthread_once" (onceHookSpec env) ∧
  HookSat externs "pthread_key_create" (Libc.keyCreateFreeSpec env.T) ∧
  HookSat externs "pthread_getspecific" (Libc.getSpecificSpec env.T.toPthread) ∧
  HookSat externs "pthread_setspecific" (Libc.setSpecificSpec env.T.toPthread) ∧
  HookSat externs "pthread_mutex_lock" (Libc.mutexLockSpec env.T.toPthread) ∧
  HookSat externs "pthread_mutex_unlock" (Libc.mutexUnlockSpec env.T.toPthread)

/-- The hooks call a reliable C library: besides `HooksOk`, `malloc` and `calloc` meet the shared no-fail
contracts (a nonzero size never gives `NULL`), and `pthread_key_create`, `pthread_setspecific` and
`pthread_mutex_lock` always return 0 (`Libc_Malloc`, `Libc_PthreadKeys`, `Libc_Pthread`). -/
def ReliableHooks (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  HookSat externs "malloc" (Libc.mallocNoFailSpec env.A env.ea) ∧
  HookSat externs "calloc" (Libc.callocNoFailSpec env.A env.ea) ∧
  HookSat externs "pthread_key_create" (Libc.keyCreateFreeNoFailSpec env.T) ∧
  HookSat externs "pthread_setspecific" (Libc.setSpecificNoFailSpec env.T.toPthread) ∧
  HookSat externs "pthread_mutex_lock" (Libc.mutexLockNoFailSpec env.T.toPthread)

/-- The hypotheses every contract is stated under: the CPU reports FP and Advanced SIMD; the library
is `Placeable` under `env.pl` and laid out as a real link lays it out (`LinkOk`); the two weak
references are left undefined; the threads interface is musl's (40-byte mutexes, the size of
`g_destructors_lock`); the hooks meet the shared contracts (`HooksOk`), and, when `env.reliable`, the
no-fail ones too (`ReliableHooks`). -/
def EnvOk (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  CpuOk cpu ∧ lib.Placeable env.pl ∧ Link.PlacedLib.LinkOk lib env.pl externs ∧
  env.pl.undefWeak "OPENSSL_memory_alloc" = true ∧ env.pl.undefWeak "OPENSSL_memory_free" = true ∧
  env.T.mutexBytes = 40 ∧ HooksOk env externs ∧ (env.reliable = true → ReliableHooks env externs)

/-- The v2 judgment for the function at `entry`: for every CPU, environment and hooks with `EnvOk`,
`Arm64.V2.subroutine_ok` holds for the placed program at `entry env.pl`, for `spec cpu env` with the
read-only data lent (`withData`) and every address its precondition owns or reads below `2^48`. -/
def codeOk {α : Type} (entry : Placement → BitVec 64) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  ∀ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)), EnvOk cpu env externs →
    V2.subroutine_ok V2.isa cpu (lib.program env.pl externs) (entry env.pl)
      (UserSpace.Spec.within (withData env.pl (spec cpu env)))

/-- `codeOk` at the block symbol `fnName`, which is a symbol of the text block. -/
def internalOk {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.text.symbols.map Prod.fst ∧ codeOk (fun pl => lib.fnAddr pl fnName) spec

/-- `internalOk` for an exported function: `fnName` is also one of the library's exports. -/
def publicOk {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.exports ∧ internalOk fnName spec

/-- `codeOk` without the bound on addresses: the precondition may own or read bytes anywhere in the
64-bit address space. For the functions whose behaviour does not depend on where their buffers lie
(no signed comparison of lengths or pointers, no pointer-plus-length comparison), this is the
stronger statement. -/
def codeOkAll {α : Type} (entry : Placement → BitVec 64) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  ∀ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)), EnvOk cpu env externs →
    V2.subroutine_ok V2.isa cpu (lib.program env.pl externs) (entry env.pl) (withData env.pl (spec cpu env))

/-- `internalOk` without the bound on addresses (`codeOkAll`). -/
def internalOkAll {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.text.symbols.map Prod.fst ∧ codeOkAll (fun pl => lib.fnAddr pl fnName) spec

/-- `publicOk` without the bound on addresses (`codeOkAll`). -/
def publicOkAll {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.exports ∧ internalOkAll fnName spec

/-! ## The error queue

`OPENSSL_PUT_ERROR(lib, reason)` pushes `ERR_PACK(lib, reason) = lib << 24 | reason` onto the
calling thread's error queue, a ring of 16 slots holding at most 15 errors: a push onto a full queue
drops the oldest. `ERR_get_error` removes and returns the oldest, `0` when the queue is empty.

The queue lives in the thread's error state, which the library allocates and registers (a
thread-local value) the first time a push, `ERR_get_error` or `ERR_clear_error` needs it. Until then
the thread has none; when the allocation or the registration fails, the call goes on without one, and
a push is dropped. Once the state exists every push lands. -/

/-- `ERR_PACK(lib, reason)`. -/
def errPack (l r : Nat) : BitVec 32 := BitVec.ofNat 32 (l * 2 ^ 24 + r)

/-- `ERR_LIB_CRYPTO`. -/ def libCrypto : Nat := 14
/-- `ERR_LIB_CIPHER`. -/ def libCipher : Nat := 30
/-- `CIPHER_R_BAD_DECRYPT`. -/ def eBadDecrypt : BitVec 32 := errPack libCipher 101
/-- `CIPHER_R_BUFFER_TOO_SMALL`. -/ def eBufferTooSmall : BitVec 32 := errPack libCipher 103
/-- `CIPHER_R_OUTPUT_ALIASES_INPUT`. -/ def eOutputAliasesInput : BitVec 32 := errPack libCipher 115
/-- `CIPHER_R_TOO_LARGE`. -/ def eTooLarge : BitVec 32 := errPack libCipher 117
/-- `CIPHER_R_UNSUPPORTED_KEY_SIZE`. -/ def eUnsupportedKeySize : BitVec 32 := errPack libCipher 120
/-- `CIPHER_R_UNSUPPORTED_NONCE_SIZE`. -/ def eUnsupportedNonceSize : BitVec 32 := errPack libCipher 121
/-- `CIPHER_R_UNSUPPORTED_TAG_SIZE`. -/ def eUnsupportedTagSize : BitVec 32 := errPack libCipher 122
/-- `ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED` in `ERR_LIB_CIPHER`. -/ def eShouldNotHaveBeenCalled : BitVec 32 := errPack libCipher 66
/-- `ERR_R_OVERFLOW` in `ERR_LIB_CIPHER`. -/ def eOverflow : BitVec 32 := errPack libCipher 69
/-- `ERR_R_MALLOC_FAILURE` in `ERR_LIB_CRYPTO`. -/ def eMallocFailure : BitVec 32 := errPack libCrypto 65

/-- The queue `q` after pushing `c`: at most the 15 most recent errors. -/
def errPush (q : List (BitVec 32)) (c : BitVec 32) : List (BitVec 32) :=
  (q ++ [c]).drop (q.length + 1 - 15)

/-- The calling thread's error state: `none` while it has none, `some q` once it exists, holding the
queue `q`, oldest first. -/
abbrev ErrQ : Type := Option (List (BitVec 32))

/-- After a push of `c` the error state `s` has become `s'`: with a state, `c` is pushed onto its queue;
without one, a state holding just `c` was created, or, only when the C library is not reliable (`rel`
false), the error was dropped and there is still none. -/
def Pushed (rel : Bool) (s : ErrQ) (c : BitVec 32) (s' : ErrQ) : Prop :=
  match s with
  | some q => s' = some (errPush q c)
  | none => s' = some [c] ∨ (rel = false ∧ s' = none)

/-- After a call that looks the error state up without pushing (`ERR_get_error`, `ERR_clear_error`), the
state `s`, with its queue already updated by the call, is `s'`: kept when it exists; otherwise an
empty one was created, or, only when the C library is not reliable, there is still none. -/
def Looked (rel : Bool) (s : ErrQ) (s' : ErrQ) : Prop :=
  match s with
  | some q => s' = some q
  | none => s' = some [] ∨ (rel = false ∧ s' = none)

/-! ## The library state

A representation of the library's state for the calling thread, `Rep env s`, holds the library's
writable data objects and what the library keeps through the C library (the `pthread_once_t` once
its routine has run, the thread-local key, the thread's thread-local array and error state, blocks of
`env.A`); `s` is the thread's error state (`ErrQ`). The goals assert that some representation is
satisfied by the load image (`bssInit`) and the C library's capacity for a key (`keyFree`) without an
error state and is kept by every call. -/

/-- A representation of the library's state: environment, error state. -/
abbrev LibRep : Type := LibEnv → ErrQ → SepProp

/-- The library state with error state `s`, the allocator's pool, and the calling thread's `errno`
(some value): what every call that may push an error or allocate owns. -/
def libState (Rep : LibRep) (env : LibEnv) (s : ErrQ) : SepProp :=
  Rep env s ∗ env.A.pool ∗ Libc.errnoAny env.ea

/-- After the call, the library state with some error state `s'` satisfying `P s'`. -/
def libStateAfter (Rep : LibRep) (env : LibEnv) (P : ErrQ → Prop) : SepProp :=
  ∃∗ s' : ErrQ, ⌜P s'⌝ ∗ libState Rep env s'

/-- After a push of `c` onto the error state `s` (`Pushed`). -/
def libPushed (Rep : LibRep) (env : LibEnv) (s : ErrQ) (c : BitVec 32) : SepProp :=
  libStateAfter Rep env (Pushed env.reliable s c)

/-! ## `EVP_AEAD_CTX`

`struct evp_aead_ctx_st { const EVP_AEAD *aead; union { uint8_t opaque[560]; uint64_t alignment; }
state; uint8_t tag_len; }` (`include/openssl/aead.h`): 576 bytes, 8-aligned. The two AEADs keep the
32-byte key in `state[0..32)`. -/

/-- The size of `EVP_AEAD_CTX`. -/
def ctxSize : Nat := 576

/-- The 576 bytes `c` of a context initialised for `k` under `pl` with `key` and tag length `tl`:
the `aead` pointer is `k`'s method table, `state[0..32)` the key, `tag_len` the byte `tl`,
`1 ≤ tl ≤ 16`; the other bytes are unconstrained. -/
def CtxOk (pl : Placement) (k : Kind) (key : List (BitVec 8)) (tl : Nat) (c : List (BitVec 8)) : Prop :=
  c.length = ctxSize ∧ c.take 8 = leN 8 (k.table pl).toNat ∧ key.length = 32 ∧
    (c.drop 8).take 32 = key ∧ c.getD 568 0#8 = BitVec.ofNat 8 tl ∧ 1 ≤ tl ∧ tl ≤ 16

/-- The context bytes `c` after a successful `EVP_AEAD_CTX_init` for `k` with `key` and tag length
`tl`: the `aead` pointer, the key and the tag length set, every other byte as in `c`. -/
def ctxAfterInit (pl : Placement) (k : Kind) (key : List (BitVec 8)) (tl : Nat) (c : List (BitVec 8)) :
    List (BitVec 8) :=
  leN 8 (k.table pl).toNat ++ key ++ (c.drop 40).take 528 ++ [BitVec.ofNat 8 tl] ++ c.drop 569

/-- The context bytes `c` with the `aead` pointer `NULL` and every other byte as in `c`. -/
def ctxCleared (c : List (BitVec 8)) : List (BitVec 8) := zeros 8 ++ c.drop 8

/-- The `aead` pointer of the context bytes `c`: either `NULL` or one of the library's two method tables. -/
def AeadPtrOk (pl : Placement) (c : List (BitVec 8)) : Prop :=
  c.length = ctxSize ∧ (c.take 8 = zeros 8 ∨ ∃ k : Kind, c.take 8 = leN 8 (k.table pl).toNat)

/-- The tag length `EVP_AEAD_CTX_init` stores for the requested `tagLen`: 16 for 0. -/
def effTagLen (tagLen : Nat) : Nat := if tagLen = 0 then 16 else tagLen

/-- The error `EVP_AEAD_CTX_init` pushes for a key of `keyLen` bytes and requested tag length
`tagLen`, if any. -/
def initErr (keyLen tagLen : Nat) : Option (BitVec 32) :=
  if keyLen ≠ 32 then some eUnsupportedKeySize
  else if 16 < tagLen then some eTooLarge
  else none

/-! ### Allocations of `OPENSSL_malloc`

`OPENSSL_malloc(n)` allocates `n + 8` bytes with `malloc` and returns the address 8 bytes in, the
first 8 bytes holding `n`; `OPENSSL_free(p)` reads `n` back, zeroes the `n + 8` bytes and frees. -/

/-- A block of `OPENSSL_malloc` for `n` bytes at `p` of the allocator `A`, the `n` bytes not
included: the `malloc` block of `n + 8` bytes at `p - 8` (its token), its first 8 bytes holding `n`. -/
def opensslBlock (A : Arm64.Allocator) (p : BitVec 64) (n : Nat) : SepProp :=
  ⌜p ≠ 8#64 ∧ (p - 8#64).toNat % Libc.mallocAlign = 0⌝ ∗
    UserSpace.within (A.live (p - 8#64) (n + 8) ∗ ((p - 8#64) ↦ₛ leN 8 n))

/-! ## Input and output buffers

A call reads `n` input bytes at `inp` and writes an output region of `m ≥ n` bytes at `out`
(`m = n` for an iovec; for `EVP_AEAD_CTX_seal` and `_open` the output region is the whole
`max_out_len` bytes). Three layouts: in place (`inp = out`, one owned region), separate (disjoint
regions, the input owned or read-only), and overlapping (`inp ≠ out` and the first `n` bytes from
each overlap, inside one owned buffer at `base`), which the library refuses with
`CIPHER_R_OUTPUT_ALIASES_INPUT`. -/

/-- The layout of an input and an output region. -/
inductive IoMode where
  | inPlace
  | separate (ro : Bool)
  | overlap
  deriving DecidableEq, Repr

/-- An input of `x.length` bytes at `inp` and an output region at `out` holding `o` before the call;
for `overlap`, the owned buffer `buf` at `base` holding both, and the first `chk` bytes at `inp` and
at `out` intersect. -/
structure IoBuf where
  mode : IoMode
  inp : BitVec 64
  out : BitVec 64
  base : BitVec 64
  x : List (BitVec 8)
  o : List (BitVec 8)
  buf : List (BitVec 8)
  /-- The length the library's alias check compares (`overlap`: the first `chk` bytes at `inp` and
  at `out` intersect). -/
  chk : Nat

/-- The ranges of `n` bytes at `a` and at `b` intersect. -/
def RangesMeet (a b : BitVec 64) (n : Nat) : Prop :=
  a.toNat < b.toNat + n ∧ b.toNat < a.toNat + n

/-- The layout is consistent: in place, the input is the first bytes of the output region; for
`overlap`, both regions lie in `buf` at the offsets `inp - base` and `out - base`, `inp ≠ out`, and
the first `chk` bytes of each intersect. -/
def IoBuf.Ok (b : IoBuf) : Prop :=
  match b.mode with
  | .inPlace => b.inp = b.out ∧ b.x.length ≤ b.o.length ∧ b.o.take b.x.length = b.x
  | .separate _ => True
  | .overlap =>
    b.inp ≠ b.out ∧ b.base.toNat ≤ b.inp.toNat ∧ b.base.toNat ≤ b.out.toNat ∧
      b.inp.toNat + b.x.length ≤ b.base.toNat + b.buf.length ∧
      b.out.toNat + b.o.length ≤ b.base.toNat + b.buf.length ∧
      b.x = (b.buf.drop (b.inp - b.base).toNat).take b.x.length ∧
      b.o = (b.buf.drop (b.out - b.base).toNat).take b.o.length ∧
      RangesMeet b.inp b.out b.chk

/-- The buffers before the call. -/
def IoBuf.pre (b : IoBuf) : SepProp :=
  ⌜b.Ok⌝ ∗
    match b.mode with
    | .inPlace => b.out ↦ₛ b.o
    | .separate ro => bytesIn ro b.inp b.x ∗ (b.out ↦ₛ b.o)
    | .overlap => b.base ↦ₛ b.buf

/-- The buffers after the call, the output region holding `y` (`y.length = o.length`). -/
def IoBuf.post (b : IoBuf) (y : List (BitVec 8)) : SepProp :=
  match b.mode with
  | .inPlace => b.out ↦ₛ y
  | .separate ro => bytesIn ro b.inp b.x ∗ (b.out ↦ₛ y)
  | .overlap =>
    let j := (b.out - b.base).toNat
    b.base ↦ₛ (b.buf.take j ++ y ++ b.buf.drop (j + y.length))

/-- In place or separate (the layouts the kernels accept). -/
def IoBuf.NoAlias (b : IoBuf) : Prop := b.mode ≠ .overlap

/-- Where an argument the call only reads (the AD, the nonce, a key) lies: in a region of its own,
read-only or owned (`own ro`), or inside memory that other clauses of the precondition own (`inside`),
such as the call's output region or its input. -/
inductive ArgAt where
  | own (ro : Bool)
  | inside
  deriving DecidableEq, Repr

/-- The bytes `bs` at `a` are those of the entry state `s0`'s memory, and each lies in one of the
regions `rs` (address, length), which the precondition owns through other clauses. -/
def ReadInside (s0 : State) (a : BitVec 64) (bs : List (BitVec 8)) (rs : List (BitVec 64 × Nat)) : Prop :=
  s0.mem.readBytes a bs.length = bs ∧
    ∀ i, i < bs.length → ∃ r ∈ rs, InRegion r.1 r.2 (a + BitVec.ofNat 64 i)

/-- A read argument `bs` at `a` before the call: owned on its own, or inside the regions `rs`. -/
def argPre (at_ : ArgAt) (s0 : State) (rs : List (BitVec 64 × Nat)) (a : BitVec 64) (bs : List (BitVec 8)) :
    SepProp :=
  match at_ with
  | .own ro => bytesIn ro a bs
  | .inside => ⌜ReadInside s0 a bs rs⌝

/-- A read argument after the call: given back when owned on its own; inside, the regions it lies in
are described by the other clauses. -/
def argPost (at_ : ArgAt) (a : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  match at_ with
  | .own ro => bytesIn ro a bs
  | .inside => emp

/-! ## ChaCha20 (`crypto/chacha`)

`ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` (`chacha-armv8.pl`) take the key as eight words
and `counter[4]` as the 32-bit block counter followed by the nonce's three words; their documented
precondition is that the counter does not overflow. `CRYPTO_chacha_20` (`chacha.cc`) splits its input
where the 32-bit counter wraps, so it equals RFC 8439's `chacha20_encrypt` (block counter modulo
`2^32`) for every length. -/

/-- Ghost of the ChaCha20 contracts: the buffers, whether the key and the counter block (for
`CRYPTO_chacha_20`, the nonce) are read-only, the key, the counter, the nonce, and whether the key or
the nonce lies inside the data buffers (`keyIn`, `nonceIn`) rather than in a region of its own. -/
structure ChachaG where
  io : IoBuf
  roK : Bool
  roC : Bool
  key : List (BitVec 8)
  ctr : BitVec 32
  nonce : List (BitVec 8)
  keyIn : Bool := false
  nonceIn : Bool := false

/-- The data buffers of `g`: its input and its output region (one region when in place). -/
def ChachaG.bufRegions (g : ChachaG) : List (BitVec 64 × Nat) :=
  [(g.io.inp, g.io.x.length), (g.io.out, g.io.o.length)]

/-- Where the ChaCha20 functions read a key lying inside their data buffers (`keyIn`): the input when it
is a separate buffer, which the call never writes; and, when the 32-bit block counter does not wrap
(`ctr + ⌈n / 64⌉ ≤ 2^32`), also memory the call writes (the output, an in-place buffer). On a wrap
`CRYPTO_chacha_20` calls the assembly a second time, which reads the key again after the first call
wrote its part of the output. -/
def ChachaG.keyRegions (g : ChachaG) : List (BitVec 64 × Nat) :=
  if g.ctr.toNat + (g.io.x.length + 63) / 64 ≤ 2 ^ 32 then g.bufRegions
  else match g.io.mode with
    | .separate _ => [(g.io.inp, g.io.x.length)]
    | _ => []

/-- The key of `g` before the call: on its own (owned or read-only), or inside `keyRegions`, read as on
entry. -/
def ChachaG.keyPre (g : ChachaG) (s0 : State) (a : BitVec 64) : SepProp :=
  argPre (if g.keyIn then .inside else .own g.roK) s0 g.keyRegions a g.key

/-- The key after the call: given back when on its own. -/
def ChachaG.keyPost (g : ChachaG) (a : BitVec 64) : SepProp :=
  argPost (if g.keyIn then .inside else .own g.roK) a g.key

/-- Contract of `ChaCha20_ctr32_nohw` / `ChaCha20_ctr32_neon(out, in, in_len, key, counter)` (`x0`–`x4`)
with a stack frame of `fr` bytes, ghost `g`: entered with `in_len = n ≥ minLen` input bytes at `in`
and `n` output bytes at `out` (in place or separate), the 32-byte key at `key` (on its own, or inside
the data buffers: `ChachaG.keyRegions`), the counter block (the counter `ctr`, then the 12-byte nonce) at
`counter`, and `ctr + ⌈n / 64⌉ ≤ 2^32`, it returns with `chacha20_encrypt(key, ctr, nonce, in)` at
`out`, the key as on entry. -/
def ctr32Spec (fr minLen : Nat) : Spec ChachaG where
  pre g s0 :=
    ⌜g.io.NoAlias ∧ g.key.length = 32 ∧ g.nonce.length = 12 ∧ g.io.o.length = g.io.x.length ∧
        (s0.readReg64 .x2).toNat = g.io.x.length ∧ minLen ≤ g.io.x.length ∧ 0 < g.io.x.length ∧
        g.ctr.toNat + (g.io.x.length + 63) / 64 ≤ 2 ^ 32 ∧
        g.io.inp = s0.readReg64 .x1 ∧ g.io.out = s0.readReg64 .x0⌝ ∗
      g.io.pre ∗ g.keyPre s0 (s0.readReg64 .x3) ∗
      bytesIn g.roC (s0.readReg64 .x4) (leN 4 g.ctr.toNat ++ g.nonce) ∗ frame s0 fr
  post g s0 _ :=
    g.io.post (chacha20Encrypt g.key g.ctr g.nonce g.io.x) ∗ g.keyPost (s0.readReg64 .x3) ∗
      bytesIn g.roC (s0.readReg64 .x4) (leN 4 g.ctr.toNat ++ g.nonce) ∗ frame s0 fr

/-- Contract of `CRYPTO_chacha_20(out, in, in_len, key, nonce, counter)` (`x0`–`x4`, `w5`), ghost
`g`: entered with `in_len = n` input bytes at `in` and `n` output bytes at `out` (in place or
separate), the 32-byte key at `key` (on its own, or inside the data buffers: `ChachaG.keyRegions`), the
12-byte nonce at `nonce` (on its own, or anywhere inside the input or the output), `w5 = ctr`, and a stack
frame of `fr` bytes, it returns with `chacha20_encrypt(key, ctr, nonce, in)` at `out`, the key and the
nonce as on entry. -/
def chacha20Spec (fr : Nat) : Spec ChachaG where
  pre g s0 :=
    ⌜g.io.NoAlias ∧ g.key.length = 32 ∧ g.nonce.length = 12 ∧ g.io.o.length = g.io.x.length ∧
        (s0.readReg64 .x2).toNat = g.io.x.length ∧ s0.readReg32 .x5 = g.ctr ∧
        g.io.inp = s0.readReg64 .x1 ∧ g.io.out = s0.readReg64 .x0⌝ ∗
      g.io.pre ∗ g.keyPre s0 (s0.readReg64 .x3) ∗
      argPre (if g.nonceIn then .inside else .own g.roC) s0 g.bufRegions (s0.readReg64 .x4) g.nonce ∗
      frame s0 fr
  post g s0 _ :=
    g.io.post (chacha20Encrypt g.key g.ctr g.nonce g.io.x) ∗ g.keyPost (s0.readReg64 .x3) ∗
      argPost (if g.nonceIn then .inside else .own g.roC) (s0.readReg64 .x4) g.nonce ∗ frame s0 fr

/-- Contract of `CRYPTO_hchacha20(out, key, nonce)` (`x0`–`x2`), ghost `(roK, roN, key, nonce)`:
entered owning 32 bytes at `out`, with the 32-byte key at `key` and the 16-byte nonce at `nonce`, and
a stack frame of `fr` bytes, it returns with HChaCha20 of the key and the nonce at `out`. -/
def hchachaSpec (fr : Nat) : Spec (Bool × Bool × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    ⌜g.2.2.1.length = 32 ∧ g.2.2.2.length = 16⌝ ∗ memRegion (s0.readReg64 .x0) 32 ∗
      bytesIn g.1 (s0.readReg64 .x1) g.2.2.1 ∗ bytesIn g.2.1 (s0.readReg64 .x2) g.2.2.2 ∗ frame s0 fr
  post g s0 _ :=
    (s0.readReg64 .x0 ↦ₛ hchacha20 g.2.2.1 g.2.2.2) ∗ bytesIn g.1 (s0.readReg64 .x1) g.2.2.1 ∗
      bytesIn g.2.1 (s0.readReg64 .x2) g.2.2.2 ∗ frame s0 fr

/-! ## Poly1305 (`crypto/poly1305/poly1305.cc`)

Streaming contracts with a representation predicate, as for the published Poly1305 mission: a
representation `PolyRep a st key m` relates the address `a` of a `poly1305_state` (512 bytes), its
bytes `st`, the 32-byte key and the message absorbed so far. -/

/-- Representation predicates of the Poly1305 state: address, state bytes, key, message so far. -/
abbrev PolyRep : Type :=
  BitVec 64 → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop

/-- Contract of `CRYPTO_poly1305_init(state, key)` with a frame of `fr` bytes, ghost
`(roK, st, key)`: entered owning the 512 bytes `st` at `state` and with the 32-byte key at `key`, it
returns with state bytes `st'` such that `Rep state st' key []`. -/
def polyInitSpec (fr : Nat) (Rep : PolyRep) : Spec (Bool × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    ⌜g.2.1.length = 512 ∧ g.2.2.length = 32⌝ ∗ (s0.readReg64 .x0 ↦ₛ g.2.1) ∗
      bytesIn g.1 (s0.readReg64 .x1) g.2.2 ∗ frame s0 fr
  post g s0 _ :=
    (∃∗ st' : List (BitVec 8), ⌜st'.length = 512 ∧ Rep (s0.readReg64 .x0) st' g.2.2 []⌝ ∗
        (s0.readReg64 .x0 ↦ₛ st')) ∗ bytesIn g.1 (s0.readReg64 .x1) g.2.2 ∗ frame s0 fr

/-- Contract of `CRYPTO_poly1305_update(state, in, in_len)` with a frame of `fr` bytes, ghost
`(ro, st, key, m, inp)`: entered owning `st` at `state` with `Rep state st key m` and the bytes `inp`
at `in`, `in_len = inp.length`, it returns with state bytes `st'` such that
`Rep state st' key (m ++ inp)`. -/
def polyUpdateSpec (fr : Nat) (Rep : PolyRep) :
    Spec (Bool × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (ro, st, key, m, inp) =>
      ⌜st.length = 512 ∧ Rep (s0.readReg64 .x0) st key m ∧ (s0.readReg64 .x2).toNat = inp.length⌝ ∗
        (s0.readReg64 .x0 ↦ₛ st) ∗ bytesIn ro (s0.readReg64 .x1) inp ∗ frame s0 fr
  post g s0 _ :=
    match g with
    | (ro, _, key, m, inp) =>
      (∃∗ st' : List (BitVec 8), ⌜st'.length = 512 ∧ Rep (s0.readReg64 .x0) st' key (m ++ inp)⌝ ∗
          (s0.readReg64 .x0 ↦ₛ st')) ∗ bytesIn ro (s0.readReg64 .x1) inp ∗ frame s0 fr

/-- Contract of `CRYPTO_poly1305_finish(state, mac)` with a frame of `fr` bytes, ghost
`(st, key, m, mac)`: entered owning `st` at `state` with `Rep state st key m` and 16 bytes at `mac`,
it returns with `poly1305_mac(m, key)` at `mac` and some 512 bytes at `state`. -/
def polyFinishSpec (fr : Nat) (Rep : PolyRep) :
    Spec (List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    match g with
    | (st, key, m, mac) =>
      ⌜st.length = 512 ∧ Rep (s0.readReg64 .x0) st key m ∧ mac.length = 16⌝ ∗
        (s0.readReg64 .x0 ↦ₛ st) ∗ (s0.readReg64 .x1 ↦ₛ mac) ∗ frame s0 fr
  post g s0 _ :=
    match g with
    | (_, key, m, _) =>
      (∃∗ st' : List (BitVec 8), ⌜st'.length = 512⌝ ∗ (s0.readReg64 .x0 ↦ₛ st')) ∗
        (s0.readReg64 .x1 ↦ₛ Poly1305Boringssl.poly1305Mac m key) ∗ frame s0 fr

/-- Contract of `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`), ghost `(roA, roB, as, bs)`: entered with
`len` bytes `as` at `a` and `bs` at `b`, it returns `0` in `w0` exactly when `as = bs`. It uses no
stack. -/
def memcmpSpec : Spec (Bool × Bool × List (BitVec 8) × List (BitVec 8)) where
  pre g s0 :=
    ⌜g.2.2.1.length = g.2.2.2.length ∧ (s0.readReg64 .x2).toNat = g.2.2.1.length⌝ ∗
      bytesIn g.1 (s0.readReg64 .x0) g.2.2.1 ∗ bytesIn g.2.1 (s0.readReg64 .x1) g.2.2.2
  post g s0 sf :=
    ⌜sf.readReg32 .x0 = 0#32 ↔ g.2.2.1 = g.2.2.2⌝ ∗
      bytesIn g.1 (s0.readReg64 .x0) g.2.2.1 ∗ bytesIn g.2.1 (s0.readReg64 .x1) g.2.2.2

/-! ## The AEAD kernels (`crypto/cipher/asm/chacha20_poly1305_armv8.pl`)

`chacha20_poly1305_seal(out, in, len, ad, ad_len, data)` and
`chacha20_poly1305_open(out, in, len, ad, ad_len, data)`: `data` holds the 32-byte key, the 32-bit
counter (0 from every caller), the 12-byte nonce and, for seal, the address and length of an extra
ciphertext; the kernel writes the tag to the first 16 bytes of `data`. The internal routine
`.Lpoly_hash_ad_internal`, 320 bytes before `chacha20_poly1305_seal`, absorbs the AD into the
Poly1305 accumulator kept in registers. -/

/-- The address of `.Lpoly_hash_ad_internal` under `pl`: 320 bytes before
`chacha20_poly1305_seal`, the start of the assembly object's text. -/
def hashAdAddr (pl : Placement) : BitVec 64 := lib.fnAddr pl "chacha20_poly1305_seal" - 320#64

/-- The Poly1305 accumulator `x8 + 2^64 x9 + 2^128 x10` of `s`. -/
def accOf (s : State) : Nat :=
  (s.readReg64 .x8).toNat + 2 ^ 64 * (s.readReg64 .x9).toNat + 2 ^ 128 * (s.readReg64 .x10).toNat

/-- The clamped Poly1305 key half `r = x16 + 2^64 x17` of `s`. -/
def rOf (s : State) : Nat := (s.readReg64 .x16).toNat + 2 ^ 64 * (s.readReg64 .x17).toNat

/-- The general registers `.Lpoly_hash_ad_internal` writes: `x3` and `x4` (the AD pointer and length it
consumes) and `x8`-`x14` (the accumulator and temporaries). Its only vector register is `v20`. -/
def hashAdWrites : List Nat := [3, 4, 8, 9, 10, 11, 12, 13, 14]

/-- Contract of `.Lpoly_hash_ad_internal` (registers: `x3` the AD, `x4` its length, the accumulator
in `x8`–`x10`, `r` in `x16`, `x17`, `x15 = 1`), ghost `(ro, ad)`: entered with `x4 = ad.length` bytes
`ad` at `x3`, `r` clamped (RFC 8439's `clamp`), `x15 = 1` and `x10 ≤ 4`, it returns with `x10 ≤ 4` and
the accumulator congruent modulo `2^130 - 5` to RFC 8439's loop run from the entry accumulator on
`ad | pad16(ad)`; every other general register (`hashAdWrites`) and every vector register but `v20`
keep their entry values. It uses no stack. -/
def hashAdSpec : Spec (Bool × List (BitVec 8)) where
  pre g s0 :=
    ⌜(s0.readReg64 .x4).toNat = g.2.length ∧ Poly1305Boringssl.clamp (rOf s0) = rOf s0 ∧
        s0.readReg64 .x15 = 1#64 ∧ (s0.readReg64 .x10).toNat ≤ 4⌝ ∗ bytesIn g.1 (s0.readReg64 .x3) g.2
  post g s0 sf :=
    ⌜(sf.readReg64 .x10).toNat ≤ 4 ∧
        accOf sf % Poly1305Boringssl.p1305 =
          Poly1305Boringssl.accumulate (rOf s0) (accOf s0) (g.2 ++ pad16 g.2) % Poly1305Boringssl.p1305 ∧
        (∀ i : BitVec 5, i.toNat ∉ hashAdWrites → sf.regs.read i = s0.regs.read i) ∧
        (∀ i : BitVec 5, i ≠ 20#5 → sf.vregs.read i = s0.vregs.read i)⌝ ∗
      bytesIn g.1 (s0.readReg64 .x3) g.2

/-- Ghost of the kernel contracts: the buffers, where the AD lies (on its own, or inside the output
region), whether the extra ciphertext is read-only, the key, the nonce, the AD, the extra ciphertext
and its address. -/
structure KernelG where
  io : IoBuf
  adAt : ArgAt
  roE : Bool
  key : List (BitVec 8)
  nonce : List (BitVec 8)
  ad : List (BitVec 8)
  ex : List (BitVec 8)
  exPtr : BitVec 64

/-- The lengths and registers both kernels take: `n = len` bytes in, in place or separate, and an
output region of at least `n` bytes at `out` (the kernel writes the first `n`; the AD may lie in the
rest, as when a caller's output buffer also holds the tag); `ad_len` bytes of AD; key 32 and nonce 12
bytes; less than `2^38 - 64` bytes of ciphertext in all (what every caller checks). -/
def KernelPre (g : KernelG) (s0 : State) : Prop :=
  g.io.NoAlias ∧ g.key.length = 32 ∧ g.nonce.length = 12 ∧ g.io.x.length ≤ g.io.o.length ∧
    (s0.readReg64 .x2).toNat = g.io.x.length ∧ (s0.readReg64 .x4).toNat = g.ad.length ∧
    g.io.x.length + g.ex.length < 2 ^ 38 - 64 ∧ g.io.inp = s0.readReg64 .x1 ∧ g.io.out = s0.readReg64 .x0

/-- The region the kernels may read the AD from when it lies inside memory they write: the output
region. -/
def KernelG.outRegion (g : KernelG) : List (BitVec 64 × Nat) := [(g.io.out, g.io.o.length)]

/-- Contract of `chacha20_poly1305_seal` with a stack frame of `fr` bytes, ghost `g`: entered with
the plaintext at `in`, the output region at `out`, the AD at `ad` (on its own, or inside the output
region), the 64-byte `data` holding the key, the counter 0, the nonce, and the address and length of
the extra ciphertext (readable there), it returns with `chacha20_encrypt(key, 1, nonce, plaintext)`
in the first `len` bytes at `out` (the rest of the region kept) and, in the first 16 bytes of `data`,
RFC 8439's tag over the AD (as on entry) and that ciphertext followed by the extra ciphertext. -/
def kernelSealSpec (fr : Nat) : Spec KernelG where
  pre g s0 :=
    ⌜KernelPre g s0⌝ ∗ g.io.pre ∗ argPre g.adAt s0 g.outRegion (s0.readReg64 .x3) g.ad ∗
      (s0.readReg64 .x5 ↦ₛ (g.key ++ zeros 4 ++ g.nonce ++ leN 8 g.exPtr.toNat ++ leN 8 g.ex.length)) ∗
      bytesIn g.roE g.exPtr g.ex ∗ frame s0 fr
  post g s0 _ :=
    let ct := chacha20Encrypt g.key 1#32 g.nonce g.io.x
    g.io.post (ct ++ g.io.o.drop g.io.x.length) ∗ argPost g.adAt (s0.readReg64 .x3) g.ad ∗
      (∃∗ rest : List (BitVec 8), ⌜rest.length = 48⌝ ∗
        (s0.readReg64 .x5 ↦ₛ (aeadTag g.key g.nonce g.ad (ct ++ g.ex) ++ rest))) ∗
      bytesIn g.roE g.exPtr g.ex ∗ frame s0 fr

/-- Contract of `chacha20_poly1305_open` with a stack frame of `fr` bytes, ghost `g` (`ex` empty):
entered with the ciphertext at `in`, the output region at `out`, the AD at `ad` (on its own, or inside
the output region), the 48-byte `data` holding the key, the counter 0 and the nonce, it returns with
`chacha20_encrypt(key, 1, nonce, ciphertext)` in the first `len` bytes at `out` (the rest of the region
kept) and, in the first 16 bytes of `data`, RFC 8439's tag over the AD (as on entry) and the
ciphertext. -/
def kernelOpenSpec (fr : Nat) : Spec KernelG where
  pre g s0 :=
    ⌜KernelPre g s0 ∧ g.ex = []⌝ ∗ g.io.pre ∗ argPre g.adAt s0 g.outRegion (s0.readReg64 .x3) g.ad ∗
      (s0.readReg64 .x5 ↦ₛ (g.key ++ zeros 4 ++ g.nonce)) ∗ frame s0 fr
  post g s0 _ :=
    let pt := chacha20Encrypt g.key 1#32 g.nonce g.io.x
    g.io.post (pt ++ g.io.o.drop g.io.x.length) ∗ argPost g.adAt (s0.readReg64 .x3) g.ad ∗
      (∃∗ rest : List (BitVec 8), ⌜rest.length = 32⌝ ∗
        (s0.readReg64 .x5 ↦ₛ (aeadTag g.key g.nonce g.ad g.io.x ++ rest))) ∗ frame s0 fr

/-! ## The thread-local and error-state layer (`crypto/thread_pthread.cc`, `crypto/err/err.cc`)

A concrete representation of the library state, `repC`, used by the internal contracts. The
thread-local layer is in one of three phases: before `thread_local_init` has run (the load image);
after it ran and failed to create the key; after it created the key `k`, whose value for the calling
thread is `NULL` or a 40-byte block of five pointers, the first (`OPENSSL_THREAD_LOCAL_ERR`) the
thread's error state. The error state is a 400-byte block: sixteen 24-byte entries (`file`, `data`,
`packed`, `line`, `mark`), `top`, `bottom` and `to_free`; the queue is `packed` of the entries after
`bottom` up to `top`, around the ring. -/

/-- The 32-bit little-endian value at byte offset `off` of `bs`. -/
def u32At (bs : List (BitVec 8)) (off : Nat) : Nat := leVal ((bs.drop off).take 4)
/-- The 64-bit little-endian value at byte offset `off` of `bs`. -/
def u64At (bs : List (BitVec 8)) (off : Nat) : Nat := leVal ((bs.drop off).take 8)

/-- The error queue held by the error-state bytes `bs`, oldest first. -/
def ringQueue (bs : List (BitVec 8)) : List (BitVec 32) :=
  let top := u32At bs 384
  let bottom := u32At bs 388
  (List.range ((top + 16 - bottom) % 16)).map fun j =>
    BitVec.ofNat 32 (u32At bs (24 * ((bottom + 1 + j) % 16) + 16))

/-- The 400 bytes `bs` are an error state holding the queue `q`: `top`, `bottom` below 16, `to_free`
and every entry's `data` `NULL`, and `ringQueue bs = q`. -/
def ErrBytesOk (bs : List (BitVec 8)) (q : List (BitVec 32)) : Prop :=
  bs.length = 400 ∧ u32At bs 384 < 16 ∧ u32At bs 388 < 16 ∧ u64At bs 392 = 0 ∧
    (∀ i, i < 16 → u64At bs (24 * i + 8) = 0) ∧ ringQueue bs = q

/-- The error state at `e`, a block of `A`, holding the queue `q`. -/
def errState (A : Arm64.Allocator) (e : BitVec 64) (q : List (BitVec 32)) : SepProp :=
  ∃∗ bs : List (BitVec 8), ⌜ErrBytesOk bs q⌝ ∗ Libc.blockWith A e bs

/-- The phase of the thread-local layer. -/
inductive TlPhase where
  | fresh
  | noKey
  | key (k : BitVec 32) (v : BitVec 64)

/-- The thread-local layer with the calling thread's `OPENSSL_THREAD_LOCAL_ERR` slot holding `e`:
`g_destructors` (slot 0 `NULL` or `err_state_free`), `g_destructors_lock` (zero bytes or unlocked),
and the once flag, `g_thread_local_key_created`, `g_thread_local_key` and the thread's value in one
of the three phases (the second only when the C library is not reliable). -/
def tlState (env : LibEnv) (e : BitVec 64) : SepProp :=
  let pl := env.pl
  (∃∗ d : BitVec 64, ⌜d = 0#64 ∨ d = addr pl errFreeSym⌝ ∗
      (pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))) ∗
  (∃∗ z : Bool, if z then pl.ρ lockSym ↦ₛ zeros 40 else env.T.mutexUnlocked (pl.ρ lockSym)) ∗
  ∃∗ ph : TlPhase,
    match ph with
    | .fresh =>
      ⌜e = 0#64⌝ ∗ (pl.ρ onceSym ↦ₛ zeros 4) ∗ (pl.ρ keyCreatedSym ↦ₛ zeros 4) ∗ (pl.ρ keySym ↦ₛ zeros 4) ∗
        env.T.keyFree
    | .noKey =>
      ⌜env.reliable = false ∧ e = 0#64⌝ ∗ env.T.onceDone (pl.ρ onceSym) ∗ (pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (pl.ρ keySym) 4 ∗ env.T.keyFree
    | .key k v =>
      env.T.onceDone (pl.ρ onceSym) ∗ (pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr pl tldSym) v ∗
        (if v = 0#64 then ⌜e = 0#64⌝ else Libc.blockWith env.A v (leN 8 e.toNat ++ zeros 32))

/-- The concrete representation of the library state with error state `s`: the thread-local layer
with the error slot `e`, `NULL` for `none`, and for `some q` the error state at `e` holding `q`. -/
def repC : LibRep := fun env s =>
  ∃∗ e : BitVec 64, tlState env e ∗
    match s with
    | none => ⌜e = 0#64⌝
    | some q => errState env.A e q

/-- Contract of `thread_local_init()`, the routine `pthread_once` runs, with a stack frame of `fr`
bytes: entered with the cells of `onceP`, it returns with `onceQ`. -/
def tliSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec Unit where
  pre _ s0 := onceP env ∗ frame s0 fr
  post _ s0 _ := onceQ env ∗ frame s0 fr

/-- Contract of `CRYPTO_get_thread_local(OPENSSL_THREAD_LOCAL_ERR)` with a frame of `fr` bytes, ghost
`e`: entered with `w0 = 0` and the thread-local layer with the error slot `e`, it returns `e`, and the
layer still has `e` in the error slot (its phase may change: the first call creates the key). -/
def getTlSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (BitVec 64) where
  pre e s0 := ⌜s0.readReg32 .x0 = 0#32⌝ ∗ tlState env e ∗ frame s0 fr
  post e s0 sf := ⌜sf.readReg64 .x0 = e⌝ ∗ tlState env e ∗ frame s0 fr

/-- Contract of `CRYPTO_set_thread_local(OPENSSL_THREAD_LOCAL_ERR, value, err_state_free)` with a frame
of `fr` bytes, ghost `s`: entered with the error slot `NULL`, `value = s` an error state with an empty
queue, the allocator's pool and `errno`, it returns 1 with the slot holding `s`, or, only when the C
library is not reliable, 0 with `s` freed and the slot still `NULL`; or the process ends for lack of
memory. -/
def setTlSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (BitVec 64) :=
  Spec.allowOom
  { pre := fun s s0 =>
      ⌜s0.readReg32 .x0 = 0#32 ∧ s0.readReg64 .x1 = s ∧ s0.readReg64 .x2 = addr env.pl errFreeSym⌝ ∗
        tlState env 0#64 ∗ errState env.A s [] ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗ frame s0 fr
    post := fun s s0 sf =>
      (if sf.readReg32 .x0 = 1#32 then tlState env s ∗ errState env.A s []
       else ⌜sf.readReg32 .x0 = 0#32 ∧ env.reliable = false⌝ ∗ tlState env 0#64) ∗
        env.A.pool ∗ Libc.errnoAny env.ea ∗ frame s0 fr }

/-- `ERR_PACK(w0, w2)` of the registers of `s`. -/
def packOf (s : State) : BitVec 32 :=
  ((s.readReg32 .x0) <<< 24) ||| (s.readReg32 .x2 &&& 0xfff#32)

/-- Contract of `ERR_put_error(library, unused, reason, file, line)` for the representation `Rep`
with a frame of `fr` bytes, ghost `s`: entered with the library state with error state `s` and not
the `ERR_LIB_SYS` (2) / reason 0 combination (which reads `errno`), it returns with `ERR_PACK(library,
reason)` pushed (`Pushed`); or, when the thread has no error state yet (allocating one), the process
ends for lack of memory. -/
def putErrorSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec ErrQ :=
  Spec.allowOomWhen
  { pre := fun s s0 =>
      ⌜s0.readReg32 .x0 ≠ 2#32 ∨ s0.readReg32 .x2 ≠ 0#32⌝ ∗ libState Rep env s ∗ frame s0 fr
    post := fun s s0 _ => libPushed Rep env s (packOf s0) ∗ frame s0 fr }
  (fun s _ _ => s = none)

/-- Contract of `ERR_get_error()` for `Rep` with a frame of `fr` bytes, ghost `s`: it returns the
oldest error of the queue, removed, or 0 when the queue is empty or the thread has no error state, and
the state is looked up (`Looked`: created if missing); or, when the thread has no error state yet, the
process ends for lack of memory. -/
def getErrorSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec ErrQ :=
  Spec.allowOomWhen
  { pre := fun s s0 => libState Rep env s ∗ frame s0 fr
    post := fun s s0 sf =>
      ⌜sf.readReg32 .x0 = (s.getD []).headD 0#32⌝ ∗
        libStateAfter Rep env (Looked env.reliable (s.map List.tail)) ∗ frame s0 fr }
  (fun s _ _ => s = none)

/-- Contract of `ERR_clear_error()` for `Rep` with a frame of `fr` bytes, ghost `s`: it returns with
the queue empty, the state looked up (`Looked`); or, when the thread has no error state yet, the
process ends for lack of memory. -/
def clearErrorSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec ErrQ :=
  Spec.allowOomWhen
  { pre := fun s s0 => libState Rep env s ∗ frame s0 fr
    post := fun s s0 _ => libStateAfter Rep env (Looked env.reliable (s.map fun _ => [])) ∗ frame s0 fr }
  (fun s _ _ => s = none)

/-- Contract of `OPENSSL_malloc(n)` for `Rep` with a frame of `fr` bytes, ghost `s`: it returns a
pointer `p` to `n` bytes of unspecified content, an `OPENSSL_malloc` block, all below `2^48`, with
the error state unchanged; or `NULL` with `ERR_R_MALLOC_FAILURE` pushed, which with a reliable C library happens only
when `n + 8` exceeds `2^64 - 1`; or the process ends for lack of memory. -/
def opensslMallocSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec ErrQ :=
  Spec.allowOom
  { pre := fun s s0 => libState Rep env s ∗ frame s0 fr
    post := fun s s0 sf =>
      let p := sf.readReg64 .x0
      let n := (s0.readReg64 .x0).toNat
      (if p = 0#64 then ⌜env.reliable = false ∨ 2 ^ 64 ≤ n + 8⌝ ∗ libPushed Rep env s eMallocFailure
       else UserSpace.within (opensslBlock env.A p n ∗ memRegion p n) ∗ libState Rep env s) ∗
        frame s0 fr }

/-- Contract of `OPENSSL_free(p)` with a frame of `fr` bytes, ghost `(p, n)`: either `p = NULL`, or an
`OPENSSL_malloc` block of `n` bytes, which the call frees. The zeroing `mem.h` documents is not
stated: the bytes leave the caller's ownership. -/
def opensslFreeSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (BitVec 64 × Nat) where
  pre g s0 :=
    ⌜s0.readReg64 .x0 = g.1⌝ ∗ env.A.pool ∗
      (if g.1 = 0#64 then emp else opensslBlock env.A g.1 g.2 ∗ memRegion g.1 g.2) ∗ frame s0 fr
  post _ s0 _ := env.A.pool ∗ frame s0 fr

/-! ## The glue (`crypto/cipher/e_chacha20poly1305.cc`)

`chacha20_poly1305_sealv(key, iovecs, out_tag, out_tag_len, nonce, aadvecs, tag_len)` and
`chacha20_poly1305_openv_detached(key, iovecs, nonce, in_tag, aadvecs, tag_len)` take each `Span` as
a pointer and a length: `key` in `x0`, `iovecs` in `x1`, `x2`, then for seal `out_tag` in `x3`,
`x4`, `out_tag_len` in `x5`, `nonce` in `x6`, `x7`, and on the stack `aadvecs` (two words) and
`tag_len`; for open `nonce` in `x3`, `x4`, `in_tag` in `x5`, `x6`, and on the stack `aadvecs` and
`tag_len`. A `CRYPTO_IOVEC` is `{out, in, len}`, a `CRYPTO_IVEC` `{in, len}`. They take the asm
kernel for at most two iovecs (seal; one for open) and one AAD chunk, and otherwise
`CRYPTO_chacha_20` with the C Poly1305; the contracts do not depend on the path. -/

/-- The 24 bytes of a `CRYPTO_IOVEC` for `v`. -/
def IoBuf.iovecBytes (v : IoBuf) : List (BitVec 8) :=
  leN 8 v.out.toNat ++ leN 8 v.inp.toNat ++ leN 8 v.x.length

/-- An AAD chunk: where it lies (on its own, read-only or owned, or inside memory the call writes),
its address, its bytes. -/
structure AadChunk where
  at_ : ArgAt
  addr : BitVec 64
  bytes : List (BitVec 8)

/-- The 16 bytes of a `CRYPTO_IVEC` for `a`. -/
def AadChunk.ivecBytes (a : AadChunk) : List (BitVec 8) :=
  leN 8 a.addr.toNat ++ leN 8 a.bytes.length

/-- The iovecs `vs`, each an output region of its input's length. -/
def iovecsPre (vs : List IoBuf) : SepProp :=
  sepAll (vs.map fun v => ⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre)

/-- The iovecs after the call, output `i` holding `ys[i]`. -/
def iovecsPost (vs : List IoBuf) (ys : List (List (BitVec 8))) : SepProp :=
  sepAll ((vs.zip ys).map fun (v, y) => v.post y)

/-- The AAD chunks before the call, those inside written memory lying in the regions `rs`. -/
def aadPre (s0 : State) (rs : List (BitVec 64 × Nat)) (as : List AadChunk) : SepProp :=
  sepAll (as.map fun a => argPre a.at_ s0 rs a.addr a.bytes)

/-- The AAD chunks after the call (`argPost`). -/
def aadPost (as : List AadChunk) : SepProp :=
  sepAll (as.map fun a => argPost a.at_ a.addr a.bytes)

/-- The output regions of the iovecs `vs`. -/
def outRegions (vs : List IoBuf) : List (BitVec 64 × Nat) := vs.map fun v => (v.out, v.o.length)

/-- `xs` cut into pieces of the lengths of `vs`'s inputs. -/
def cutLike (vs : List IoBuf) (xs : List (BitVec 8)) : List (List (BitVec 8)) :=
  (vs.foldl (fun (acc : List (List (BitVec 8)) × Nat) v =>
    (acc.1 ++ [(xs.drop acc.2).take v.x.length], acc.2 + v.x.length)) ([], 0)).1

/-- The concatenated inputs of `vs`. -/
def inputs (vs : List IoBuf) : List (BitVec 8) := vs.flatMap (·.x)

/-- The concatenated AAD. -/
def aadOf (as : List AadChunk) : List (BitVec 8) := as.flatMap (·.bytes)


/-- Zeros the size of each output of `vs`. -/
def zerosLike (vs : List IoBuf) : List (List (BitVec 8)) := vs.map fun v => zeros v.o.length

/-- The two arrays a vector call reads: the iovec array at `iv` and the AAD array at `av`
(read-only or owned, by `roI`, `roA`), and what they describe. -/
def arraysPre (roI roA : Bool) (iv av : BitVec 64) (vs : List IoBuf) (as : List AadChunk) : SepProp :=
  bytesIn roI iv (vs.flatMap (·.iovecBytes)) ∗ bytesIn roA av (as.flatMap (·.ivecBytes))

/-- The error a ChaCha20-Poly1305 seal with `room` bytes for the tag, tag length `tl`, a nonce of
`nl` bytes and `total` bytes of plaintext pushes, if any (`chacha20_poly1305_sealv`'s order). -/
def sealErrChacha (room tl nl total : Nat) : Option (BitVec 32) :=
  if room < tl then some eBufferTooSmall
  else if nl ≠ 12 then some eUnsupportedNonceSize
  else if 2 ^ 38 - 64 ≤ total then some eTooLarge
  else none

/-- The error a seal of `k` pushes, if any: XChaCha20-Poly1305 checks its 24-byte nonce first. -/
def sealErr (k : Kind) (room tl nl total : Nat) : Option (BitVec 32) :=
  match k with
  | .chacha => sealErrChacha room tl nl total
  | .xchacha => if nl ≠ 24 then some eUnsupportedNonceSize else sealErrChacha room tl 12 total

/-- The error a ChaCha20-Poly1305 open with tag length `tl`, a nonce of `nl` bytes, a tag of `tagLen`
bytes and `total` bytes of ciphertext pushes before comparing tags, if any. -/
def openErrChacha (tl nl tagLen total : Nat) : Option (BitVec 32) :=
  if nl ≠ 12 then some eUnsupportedNonceSize
  else if tagLen ≠ tl then some eBadDecrypt
  else if 2 ^ 38 - 64 ≤ total then some eTooLarge
  else none

/-- `openErrChacha` for `k`. -/
def openErr (k : Kind) (tl nl tagLen total : Nat) : Option (BitVec 32) :=
  match k with
  | .chacha => openErrChacha tl nl tagLen total
  | .xchacha => if nl ≠ 24 then some eUnsupportedNonceSize else openErrChacha tl 12 tagLen total

/-- Ghost of the vector contracts. -/
structure VecG where
  roI : Bool
  roA : Bool
  vs : List IoBuf
  as : List AadChunk
  nonceAt : ArgAt
  nonce : List (BitVec 8)
  /-- seal: the bytes at `out_tag`; open: the tag at `in_tag` -/
  tagBuf : List (BitVec 8)
  roT : Bool
  /-- the 8 bytes at `out_tag_len` (seal) or `out_total_bytes` (`openv`) -/
  lenCell : List (BitVec 8)
  q : ErrQ
  /-- seal glue: the second of two iovecs takes its input from inside the first iovec's output
  (`iovecsPreAt`); read by no other contract -/
  in2Inside : Bool := false

/-- The input lengths and the AAD lengths of `g` each add up to less than `2^64`: `IsValid` of the iovec
and AAD arrays, which the public vector functions check first (`SIZE_MAX` not exceeded). Only read-only
chunks sharing memory can break it. -/
abbrev VecG.Sized (g : VecG) : Prop := (inputs g.vs).length < 2 ^ 64 ∧ (aadOf g.as).length < 2 ^ 64

/-- The nonce or an AAD chunk of `g` lies inside memory the call writes. The glue admits this only for
the shapes `EVP_AEAD_CTX_seal`, `_open`, `_open_gather` and `_seal_scatter` pass (`InsideShape`,
`SealInsideShape`); the public vector functions, whose documentation forbids it, not at all. -/
def VecG.AnyInside (g : VecG) : Prop := g.nonceAt = .inside ∨ ∃ a ∈ g.as, a.at_ = .inside

/-- With an argument inside written memory, one iovec and one AAD chunk. -/
def VecG.InsideShape (g : VecG) : Prop := g.AnyInside → g.vs.length = 1 ∧ g.as.length = 1

/-- For a seal, with an argument inside written memory or the second input inside the first output: one AAD
chunk, and one iovec or two (the shape `EVP_AEAD_CTX_seal_scatter` with an extra input passes). -/
def VecG.SealInsideShape (g : VecG) : Prop :=
  (g.AnyInside ∨ g.in2Inside → g.as.length = 1 ∧ (g.vs.length = 1 ∨ g.vs.length = 2)) ∧
    (g.in2Inside → g.vs.length = 2)

/-- The iovecs before a seal: `iovecsPre`, except that with `in2Inside` the second of two iovecs is
separate and its input is not owned but read from inside the first iovec's output, as on entry (the shape
`EVP_AEAD_CTX_seal_scatter` passes with `extra_in` inside `out`). -/
def VecG.iovecsPreAt (g : VecG) (s0 : State) : SepProp :=
  match g.vs with
  | [v0, v1] =>
    if g.in2Inside then
      iovecsPre [v0] ∗
        ⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length ∧ (∃ ro, v1.mode = .separate ro) ∧
          ReadInside s0 v1.inp v1.x (outRegions [v0])⌝ ∗ (v1.out ↦ₛ v1.o)
    else iovecsPre g.vs
  | _ => iovecsPre g.vs

/-- The iovecs after a seal, output `i` holding `ys[i]` (`iovecsPost`; with `in2Inside` the second
input is not given back). -/
def VecG.iovecsPostAt (g : VecG) (ys : List (List (BitVec 8))) : SepProp :=
  match g.vs, ys with
  | [v0, v1], [y0, y1] => if g.in2Inside then v0.post y0 ∗ (v1.out ↦ₛ y1) else iovecsPost g.vs ys
  | _, _ => iovecsPost g.vs ys

/-- Where a seal admits the nonce and the AAD `inside`: the first iovec's output, extended over `out_tag`
(`tagR`) when there is one iovec and `out_tag` directly follows its output (the layout `EVP_AEAD_CTX_seal`
passes). -/
def VecG.sealRegions (g : VecG) (tagR : BitVec 64 × Nat) : List (BitVec 64 × Nat) :=
  match g.vs with
  | [v] => if tagR.1 = v.out + BitVec.ofNat 64 v.o.length then [(v.out, v.o.length + tagR.2)]
           else [(v.out, v.o.length)]
  | _ => outRegions (g.vs.take 1)

/-- Contract of `chacha20_poly1305_sealv` for `Rep`, with a frame of `fr` bytes, ghost
`(key, roK, tl, g)`: entered with the 32-byte key, the iovecs (in place or separate), the AAD chunks,
`out_tag` owning `tagBuf`, `out_tag_len`, the nonce, the tag length `1 ≤ tl ≤ 16`, the library state,
it returns 1 with the ChaCha20-Poly1305 ciphertext of the concatenated inputs in the outputs, cut like
the inputs, the first `tl` bytes of the tag at `out_tag` and `tl` at `out_tag_len`; or, when
`sealErrChacha` names an error, 0 with that error pushed and nothing else written; or, when it names
one and the thread has no error state yet, the process ends for lack of memory. For one AAD chunk, the
nonce and the AAD may lie inside the iovec's output or `out_tag` when there is one iovec, and inside the
first iovec's output when there are two (read as they are on entry); with two iovecs and one AAD chunk,
the second iovec's input may also lie inside the first iovec's output (`in2Inside`). -/
def gSealvSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × Bool × Nat × VecG) :=
  Spec.allowOomWhen
  { pre := fun (key, roK, tl, g) s0 =>
      let rs := g.sealRegions (s0.readReg64 .x3, g.tagBuf.length)
      ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.SealInsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.tagBuf.length ∧
        g.lenCell.length = 8 ∧ (s0.readReg64 .x7).toNat = g.nonce.length⌝ ∗
      bytesIn roK (s0.readReg64 .x0) key ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      g.iovecsPreAt s0 ∗ aadPre s0 rs g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (key, roK, tl, g) s0 sf =>
      let pt := inputs g.vs
      let ct := chacha20Encrypt key 1#32 g.nonce pt
      let tag := aeadTag key g.nonce (aadOf g.as) ct
      bytesIn roK (s0.readReg64 .x0) key ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 fr ∗
      match sealErrChacha g.tagBuf.length tl g.nonce.length pt.length with
      | some c =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ g.iovecsPostAt (g.vs.map (·.o)) ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
          (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ libPushed Rep env g.q c
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ g.iovecsPostAt (cutLike g.vs ct) ∗
          (s0.readReg64 .x3 ↦ₛ (tag.take tl ++ g.tagBuf.drop tl)) ∗ (s0.readReg64 .x5 ↦ₛ leN 8 tl) ∗
          libState Rep env g.q }
  (fun (_, _, tl, g) _ _ =>
    g.q = none ∧ (sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length).isSome)

/-- `chacha20_poly1305_openv_detached`'s call fails: `openErrChacha` names an error, or the first `tl`
bytes of RFC 8439's tag over the AAD and the ciphertext differ from `tagBuf`. -/
def gOpenvFails (key : List (BitVec 8)) (tl : Nat) (g : VecG) : Prop :=
  (openErrChacha tl g.nonce.length g.tagBuf.length (inputs g.vs).length).isSome ∨
    (aeadTag key g.nonce (aadOf g.as) (inputs g.vs)).take tl ≠ g.tagBuf

/-- Contract of `chacha20_poly1305_openv_detached` for `Rep`, with a frame of `fr` bytes, ghost
`(key, roK, tl, g)`: entered with the key, the iovecs, the nonce, the tag `tagBuf` at `in_tag`, the
AAD chunks, `1 ≤ tl ≤ 16`, the library state, it returns 1 with the decryption in the outputs when
the first `tl` bytes of RFC 8439's tag over the AAD and the concatenated inputs equal `tagBuf`; 0 with
`CIPHER_R_BAD_DECRYPT` pushed and the decryption in the outputs when they differ; 0 with the error
`openErrChacha` names pushed and nothing written when it names one; or, when the call fails and the
thread has no error state yet, the process ends for lack of memory. For one iovec and one AAD chunk,
the nonce and the AAD may lie inside the iovec's output (read as they are on entry). -/
def gOpenvSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × Bool × Nat × VecG) :=
  Spec.allowOomWhen
  { pre := fun (key, roK, tl, g) s0 =>
      let rs := outRegions g.vs
      ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
        (s0.readReg64 .x6).toNat = g.tagBuf.length⌝ ∗
      bytesIn roK (s0.readReg64 .x0) key ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
      bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (key, roK, tl, g) s0 sf =>
      let ct := inputs g.vs
      let pt := chacha20Encrypt key 1#32 g.nonce ct
      let tag := aeadTag key g.nonce (aadOf g.as) ct
      bytesIn roK (s0.readReg64 .x0) key ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗ bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
      frame s0 fr ∗
      match openErrChacha tl g.nonce.length g.tagBuf.length ct.length with
      | some c =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed Rep env g.q c
      | none =>
        iovecsPost g.vs (cutLike g.vs pt) ∗
          if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState Rep env g.q
          else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed Rep env g.q eBadDecrypt }
  (fun (key, _, tl, g) _ _ => g.q = none ∧ gOpenvFails key tl g)

/-- Contract of the method `aead_xchacha20_poly1305_sealv(ctx, iovecs, out_tag, out_tag_len, nonce,
aadvecs)` for `Rep` with a frame of `fr` bytes, ghost `(c, key, tl, roC, g)`: as `gSealvSpec` for the
context `c` (initialised for XChaCha20-Poly1305 with `key`, `tl`), the 24-byte nonce first checked,
with XChaCha20-Poly1305's ciphertext and tag. -/
def xSealvSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG) :=
  Spec.allowOomWhen
  { pre := fun (c, key, tl, roC, g) s0 =>
      let rs := g.sealRegions (s0.readReg64 .x3, g.tagBuf.length)
      ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.SealInsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.tagBuf.length ∧
        g.lenCell.length = 8 ∧ (s0.readReg64 .x7).toNat = g.nonce.length⌝ ∗
      bytesIn roC (s0.readReg64 .x0) c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      g.iovecsPreAt s0 ∗ aadPre s0 rs g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (c, key, tl, roC, g) s0 sf =>
      let pt := inputs g.vs
      let (ct, tag) := xaeadEncrypt key g.nonce (aadOf g.as) pt
      bytesIn roC (s0.readReg64 .x0) c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 fr ∗
      match sealErr .xchacha g.tagBuf.length tl g.nonce.length pt.length with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ g.iovecsPostAt (g.vs.map (·.o)) ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
          (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ libPushed Rep env g.q e
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ g.iovecsPostAt (cutLike g.vs ct) ∗
          (s0.readReg64 .x3 ↦ₛ (tag.take tl ++ g.tagBuf.drop tl)) ∗ (s0.readReg64 .x5 ↦ₛ leN 8 tl) ∗
          libState Rep env g.q }
  (fun (_, _, tl, _, g) _ _ =>
    g.q = none ∧ (sealErr .xchacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length).isSome)

/-- The XChaCha20-Poly1305 open of `aead_xchacha20_poly1305_openv_detached` fails: `openErr` names an
error, or the first `tl` bytes of the tag differ from `tagBuf`. -/
def xOpenvFails (key : List (BitVec 8)) (tl : Nat) (g : VecG) : Prop :=
  (openErr .xchacha tl g.nonce.length g.tagBuf.length (inputs g.vs).length).isSome ∨
    (Kind.tag .xchacha key g.nonce (aadOf g.as) (inputs g.vs)).take tl ≠ g.tagBuf

/-- Contract of the method `aead_xchacha20_poly1305_openv_detached(ctx, iovecs, nonce, in_tag,
aadvecs)` for `Rep` with a frame of `fr` bytes, ghost `(c, key, tl, roC, g)`: as `gOpenvSpec` for the
context `c`, with XChaCha20-Poly1305. -/
def xOpenvSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG) :=
  Spec.allowOomWhen
  { pre := fun (c, key, tl, roC, g) s0 =>
      let rs := outRegions g.vs
      ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
        (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
        (s0.readReg64 .x6).toNat = g.tagBuf.length⌝ ∗
      bytesIn roC (s0.readReg64 .x0) c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
      bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (c, key, tl, roC, g) s0 sf =>
      let ct := inputs g.vs
      let pt := Kind.stream .xchacha key g.nonce ct
      let tag := Kind.tag .xchacha key g.nonce (aadOf g.as) ct
      bytesIn roC (s0.readReg64 .x0) c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗ bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
      frame s0 fr ∗
      match openErr .xchacha tl g.nonce.length g.tagBuf.length ct.length with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed Rep env g.q e
      | none =>
        iovecsPost g.vs (cutLike g.vs pt) ∗
          if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState Rep env g.q
          else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed Rep env g.q eBadDecrypt }
  (fun (_, key, tl, _, g) _ _ => g.q = none ∧ xOpenvFails key tl g)

/-! ## The public API (`include/openssl/aead.h`, `include/openssl/err.h`)

Contracts for `k`'s method table and a representation `Rep` of the library state. Arguments beyond
the eighth are on the stack at `sp` (`wordsAt`), and are given back unchanged. Every call that may
push an error owns the library state (`libState`); it may end the process for lack of memory only on a
path that allocates: a failing call on a thread without an error state yet (which allocates one), and
the calls that allocate themselves (`EVP_AEAD_CTX_new`, `EVP_AEAD_CTX_openv` with more than 16
iovecs). -/

/-- Contract of `EVP_aead_chacha20_poly1305()` / `EVP_aead_xchacha20_poly1305()`: returns `k`'s table. -/
def getAeadSpec (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec Unit where
  pre _ _ := emp
  post _ _ sf := ⌜sf.readReg64 .x0 = k.table env.pl⌝

/-- Contract of `EVP_AEAD_key_length`, `_nonce_length`, `_max_overhead`, `_max_tag_len` on `k`'s
table, returning `v`. -/
def aeadQuerySpec (k : Kind) (v : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec Unit where
  pre _ s0 := ⌜s0.readReg64 .x0 = k.table env.pl⌝
  post _ _ sf := ⌜sf.readReg64 .x0 = BitVec.ofNat 64 v⌝

/-- Contract of `EVP_AEAD_CTX_zero(ctx)` with a frame of `fr` bytes: the 576 bytes at `ctx` zero. -/
def ctxZeroSpec (fr : Nat) (_cpu : V2.Cpu) (_env : LibEnv) : Spec Unit where
  pre _ s0 := memRegion (s0.readReg64 .x0) ctxSize ∗ frame s0 fr
  post _ s0 _ := (s0.readReg64 .x0 ↦ₛ zeros ctxSize) ∗ frame s0 fr

/-- Contract of `EVP_AEAD_CTX_init(ctx, aead, key, key_len, tag_len, impl)` and
`EVP_AEAD_CTX_init_with_direction(ctx, aead, key, key_len, tag_len, dir)` for `k`'s table, `Rep`, a
frame of `fr` bytes, ghost `(c, kb, roK, q)`: entered with the 576 bytes `c` at `ctx`, `aead` `k`'s
table, the `key_len` bytes `kb` at `key`, it returns 1 with the context initialised (`ctxAfterInit`,
tag length `tag_len`, or 16 for 0) when `key_len = 32` and `tag_len ≤ 16`; otherwise 0 with the
`aead` pointer `NULL`, the rest of `c` kept, and the error of `initErr` pushed; or, in that case and
when the thread has no error state yet, the process ends for lack of memory. -/
def ctxInitSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × List (BitVec 8) × Bool × ErrQ) :=
  Spec.allowOomWhen
  { pre := fun (c, kb, roK, q) s0 =>
      ⌜c.length = ctxSize ∧ s0.readReg64 .x1 = k.table env.pl ∧ (s0.readReg64 .x3).toNat = kb.length⌝ ∗
        (s0.readReg64 .x0 ↦ₛ c) ∗ bytesIn roK (s0.readReg64 .x2) kb ∗ libState Rep env q ∗ frame s0 fr
    post := fun (c, kb, roK, q) s0 sf =>
      bytesIn roK (s0.readReg64 .x2) kb ∗ frame s0 fr ∗
      match initErr kb.length (s0.readReg64 .x4).toNat with
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗
          (s0.readReg64 .x0 ↦ₛ ctxAfterInit env.pl k kb (effTagLen (s0.readReg64 .x4).toNat) c) ∗
          libState Rep env q
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ (s0.readReg64 .x0 ↦ₛ ctxCleared c) ∗ libPushed Rep env q e }
  (fun (_, kb, _, q) s0 _ => q = none ∧ (initErr kb.length (s0.readReg64 .x4).toNat).isSome)

/-- Contract of `EVP_AEAD_CTX_cleanup(ctx)` with a frame of `fr` bytes, ghost `c`: entered with the
context bytes `c`, whose `aead` pointer is `NULL` or one of the two tables, it returns with the `aead`
pointer `NULL` and every other byte kept (the key stays in the context). -/
def ctxCleanupSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (List (BitVec 8)) where
  pre c s0 := ⌜AeadPtrOk env.pl c⌝ ∗ (s0.readReg64 .x0 ↦ₛ c) ∗ frame s0 fr
  post c s0 _ := (s0.readReg64 .x0 ↦ₛ ctxCleared c) ∗ frame s0 fr

/-- Contract of `EVP_AEAD_CTX_new(aead, key, key_len, tag_len)` for `k`'s table, `Rep`, a frame of
`fr` bytes, ghost `(kb, roK, q)`: it returns a non-`NULL` context, an `OPENSSL_malloc` block of 576
bytes below `2^48` holding the zero context initialised as by `EVP_AEAD_CTX_init`, when the key and tag lengths
are valid (the error state unchanged); otherwise `NULL` with the error of `initErr` pushed; or, only
when the C library is not reliable, `NULL` with `ERR_R_MALLOC_FAILURE` pushed (the allocation failed);
or the process ends for lack of memory. -/
def ctxNewSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (List (BitVec 8) × Bool × ErrQ) :=
  Spec.allowOom
  { pre := fun (kb, roK, q) s0 =>
      ⌜s0.readReg64 .x0 = k.table env.pl ∧ (s0.readReg64 .x2).toNat = kb.length⌝ ∗
        bytesIn roK (s0.readReg64 .x1) kb ∗ libState Rep env q ∗ frame s0 fr
    post := fun (kb, roK, q) s0 sf =>
      let p := sf.readReg64 .x0
      let err := initErr kb.length (s0.readReg64 .x3).toNat
      bytesIn roK (s0.readReg64 .x1) kb ∗ frame s0 fr ∗
      if p = 0#64 then
        libStateAfter Rep env fun q' =>
          (env.reliable = false ∧ Pushed false q eMallocFailure q') ∨ ∃ e, err = some e ∧ Pushed env.reliable q e q'
      else
        ⌜err = none⌝ ∗
          UserSpace.within (opensslBlock env.A p ctxSize ∗
            (p ↦ₛ ctxAfterInit env.pl k kb (effTagLen (s0.readReg64 .x3).toNat) (zeros ctxSize))) ∗
          libState Rep env q }

/-- Contract of `EVP_AEAD_CTX_free(ctx)` with a frame of `fr` bytes, ghost `p`: either `ctx = p = NULL`,
or a context from `EVP_AEAD_CTX_new` (an `OPENSSL_malloc` block of 576 bytes whose `aead` pointer is
`NULL` or one of the two tables), which the call frees. The zeroing (through `OPENSSL_free`) is not
stated: the bytes leave the caller's ownership. -/
def ctxFreeSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (BitVec 64) where
  pre p s0 :=
    ⌜s0.readReg64 .x0 = p⌝ ∗ env.A.pool ∗
      (if p = 0#64 then emp
       else opensslBlock env.A p ctxSize ∗ ∃∗ c : List (BitVec 8), ⌜AeadPtrOk env.pl c⌝ ∗ (p ↦ₛ c)) ∗
      frame s0 fr
  post _ s0 _ := env.A.pool ∗ frame s0 fr

/-- Contract of `EVP_AEAD_CTX_aead(ctx)`, ghost `(c, ro)`: returns the `aead` pointer of the 576
context bytes `c`. -/
def ctxAeadSpec (_cpu : V2.Cpu) (_env : LibEnv) : Spec (List (BitVec 8) × Bool) where
  pre g s0 := ⌜g.1.length = ctxSize⌝ ∗ bytesIn g.2 (s0.readReg64 .x0) g.1
  post g s0 sf := ⌜(sf.readReg64 .x0).toNat = leVal (g.1.take 8)⌝ ∗ bytesIn g.2 (s0.readReg64 .x0) g.1

/-- Ghost of a context argument: its bytes, the key and tag length it was initialised with, and
whether it is read-only. -/
structure CtxG where
  c : List (BitVec 8)
  key : List (BitVec 8)
  tl : Nat
  ro : Bool

/-- Contract of `EVP_AEAD_CTX_get_iv(ctx, out_iv, out_len)` for `k`, `Rep`, a frame of `fr` bytes,
ghost `(x, q)`: on a context initialised for `k` it returns 0 with
`ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED` pushed (these AEADs have no IV to return); or, when the thread has
no error state yet, the process ends for lack of memory. -/
def ctxGetIvSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × ErrQ) :=
  Spec.allowOomWhen
  { pre := fun (x, q) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c⌝ ∗ bytesIn x.ro (s0.readReg64 .x0) x.c ∗ libState Rep env q ∗ frame s0 fr
    post := fun (x, q) s0 sf =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗ bytesIn x.ro (s0.readReg64 .x0) x.c ∗
        libPushed Rep env q eShouldNotHaveBeenCalled ∗ frame s0 fr }
  (fun (_, q) _ _ => q = none)

/-- Contract of `EVP_AEAD_CTX_tag_len(ctx, out_tag_len, in_len, extra_in_len)` for `k`, `Rep`, a
frame of `fr` bytes, ghost `(x, cell, q)`: on a context with tag length `tl`, it returns 1 with
`extra_in_len + tl` at `out_tag_len` when that sum is below `2^64`; otherwise 0 with 0 there and
`ERR_R_OVERFLOW` pushed; or, in that case and when the thread has no error state yet, the process
ends for lack of memory. -/
def ctxTagLenSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × List (BitVec 8) × ErrQ) :=
  Spec.allowOomWhen
  { pre := fun (x, cell, q) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ cell.length = 8⌝ ∗ bytesIn x.ro (s0.readReg64 .x0) x.c ∗
        (s0.readReg64 .x1 ↦ₛ cell) ∗ libState Rep env q ∗ frame s0 fr
    post := fun (x, _, q) s0 sf =>
      let n := (s0.readReg64 .x3).toNat + x.tl
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗ frame s0 fr ∗
      if n < 2 ^ 64 then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (s0.readReg64 .x1 ↦ₛ leN 8 n) ∗ libState Rep env q
      else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ (s0.readReg64 .x1 ↦ₛ zeros 8) ∗ libPushed Rep env q eOverflow }
  (fun (x, _, q) s0 _ => q = none ∧ 2 ^ 64 ≤ (s0.readReg64 .x3).toNat + x.tl)

/-- The length of the output region of `EVP_AEAD_CTX_seal` / `_open` for the buffers `io`, an input
of `n` bytes and `max_out_len = m`: `m`, or in place at least the input. -/
def outRegionLen (io : IoBuf) (n m : Nat) : Nat :=
  if io.mode = .inPlace then max n m else m

/-- Ghost of `EVP_AEAD_CTX_seal` / `_open` / `_seal_scatter` / `_open_gather`. -/
structure OneG where
  ctx : CtxG
  io : IoBuf
  /-- where the nonce lies (`EVP_AEAD_CTX_seal` and `_open`: possibly inside the output region) -/
  nonceAt : ArgAt
  nonce : List (BitVec 8)
  /-- where the AD lies (`EVP_AEAD_CTX_seal` and `_open`: possibly inside the output region) -/
  adAt : ArgAt
  adAddr : BitVec 64
  ad : List (BitVec 8)
  /-- where the extra input (`seal_scatter`: on its own or inside `out`) or the tag (`open_gather`: on its
  own) lies -/
  xAt : ArgAt
  xAddr : BitVec 64
  xs : List (BitVec 8)
  /-- `seal_scatter`: the bytes at `out_tag` -/
  tagBuf : List (BitVec 8)
  /-- the 8 bytes at `out_len` / `out_tag_len` -/
  lenCell : List (BitVec 8)
  q : ErrQ

/-- The output region of `EVP_AEAD_CTX_seal` / `_open`, inside which the nonce and the AD may lie. -/
def OneG.outRegion (g : OneG) : List (BitVec 64 × Nat) := [(g.io.out, g.io.o.length)]

/-- Where `EVP_AEAD_CTX_seal_scatter` admits the nonce and the AD `inside`: `out` (with an extra input,
the first of the two iovecs the glue receives). -/
def scatterRegions (g : OneG) : List (BitVec 64 × Nat) := g.outRegion

/-- The error `EVP_AEAD_CTX_seal` pushes for `g` and `max_out_len = m`, if any. -/
def ctxSealErr (k : Kind) (g : OneG) (m : Nat) : Option (BitVec 32) :=
  let n := g.io.x.length
  if m < n then some eBufferTooSmall
  else if g.io.mode = .overlap then some eOutputAliasesInput
  else sealErr k (m - n) g.ctx.tl g.nonce.length n

/-- The error `EVP_AEAD_CTX_open` pushes for `g` and `max_out_len = m`, if any: the input is a
ciphertext followed by a `tl`-byte tag. -/
def ctxOpenErr (k : Kind) (g : OneG) (m : Nat) : Option (BitVec 32) :=
  let n := g.io.x.length
  let tl := g.ctx.tl
  let ct := g.io.x.take (n - tl)
  if n < tl then some eBadDecrypt
  else if m < n - tl then some eBufferTooSmall
  else if g.io.mode = .overlap then some eOutputAliasesInput
  else match openErr k tl g.nonce.length tl (n - tl) with
    | some e => some e
    | none => if (k.tag g.ctx.key g.nonce g.ad ct).take tl = g.io.x.drop (n - tl) then none else some eBadDecrypt

/-- The error `EVP_AEAD_CTX_seal_scatter` pushes for `g`, if any. -/
def ctxScatterErr (k : Kind) (g : OneG) : Option (BitVec 32) :=
  let e := g.xs.length
  if g.tagBuf.length < e then some eBufferTooSmall
  else if g.io.mode = .overlap then some eOutputAliasesInput
  else sealErr k (g.tagBuf.length - e) g.ctx.tl g.nonce.length (g.io.x.length + e)

/-- The error `EVP_AEAD_CTX_open_gather` pushes for `g`, if any. -/
def ctxGatherErr (k : Kind) (g : OneG) : Option (BitVec 32) :=
  let tl := g.ctx.tl
  if 320 < g.xs.length then some eUnsupportedTagSize
  else if g.io.mode = .overlap then some eOutputAliasesInput
  else match openErr k tl g.nonce.length g.xs.length g.io.x.length with
    | some e => some e
    | none => if (k.tag g.ctx.key g.nonce g.ad g.io.x).take tl = g.xs then none else some eBadDecrypt

/-- Contract of `EVP_AEAD_CTX_seal(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad,
ad_len)` (`ad`, `ad_len` on the stack) for `k`, `Rep`, a frame of `fr` bytes, ghost `g`: entered with
a context initialised for `k` (tag length `tl`), the input and output region (in place, separate, or
overlapping), the nonce and the AD (each on its own, or inside the output region: `aead.h` constrains
only `in` and `out`), it returns 1 with `k`'s ciphertext of the input followed by the first `tl` bytes
of its tag, both over the nonce and the AD as on entry, at `out`, the rest of the output region kept,
and the length at `out_len`; or, when `ctxSealErr` names an error (the output region shorter than the
input, overlapping regions, or `sealErr`), 0 with the first `max_out_len` bytes at `out` zero, 0 at
`out_len`, and that error pushed; or, in that case and when the thread has no error state yet, the
process ends for lack of memory. -/
def ctxSealSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec OneG :=
  Spec.allowOomWhen
  { pre := fun g s0 =>
      let n := g.io.x.length
      let m := (s0.readReg64 .x3).toNat
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x6 ∧
        g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x7).toNat = n ∧ g.io.chk = n ∧
        g.io.o.length = outRegionLen g.io n m ∧ (s0.readReg64 .x5).toNat = g.nonce.length ∧
        g.lenCell.length = 8⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      libState Rep env g.q ∗ frame s0 fr
    post := fun g s0 sf =>
      let n := g.io.x.length
      let m := (s0.readReg64 .x3).toNat
      let tl := g.ctx.tl
      let (ct, tag) := k.encrypt g.ctx.key g.nonce g.ad g.io.x
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      match ctxSealErr k g m with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ g.io.post (zeros m ++ g.io.o.drop m) ∗ (s0.readReg64 .x2 ↦ₛ zeros 8) ∗
          libPushed Rep env g.q e
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ g.io.post (ct ++ tag.take tl ++ g.io.o.drop (n + tl)) ∗
          (s0.readReg64 .x2 ↦ₛ leN 8 (n + tl)) ∗ libState Rep env g.q }
  (fun g s0 _ => g.q = none ∧ (ctxSealErr k g (s0.readReg64 .x3).toNat).isSome)

/-- Contract of `EVP_AEAD_CTX_open(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad,
ad_len)` for `k`, `Rep`, a frame of `fr` bytes, ghost `g`: the input is a ciphertext followed by a
`tl`-byte tag, and the nonce and the AD lie each on its own or inside the output region; it returns 1
with `k`'s decryption at `out` (the rest of the output region kept) and its length at `out_len` when
the tag is the first `tl` bytes of `k`'s tag over the nonce, the AD (as on entry) and the ciphertext;
otherwise (`ctxOpenErr`) 0 with the first `max_out_len` bytes at `out` zero, 0 at `out_len`, and
`CIPHER_R_BAD_DECRYPT` (a short input or a wrong tag), `CIPHER_R_BUFFER_TOO_SMALL`,
`CIPHER_R_OUTPUT_ALIASES_INPUT` or the error of `openErr` pushed; or, in that case and when the
thread has no error state yet, the process ends for lack of memory. -/
def ctxOpenSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec OneG :=
  Spec.allowOomWhen
  { pre := fun g s0 =>
      let n := g.io.x.length
      let m := (s0.readReg64 .x3).toNat
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x6 ∧
        g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x7).toNat = n ∧ g.io.chk = n - g.ctx.tl ∧
        g.io.o.length = outRegionLen g.io n m ∧ (s0.readReg64 .x5).toNat = g.nonce.length ∧
        g.lenCell.length = 8⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      libState Rep env g.q ∗ frame s0 fr
    post := fun g s0 sf =>
      let n := g.io.x.length
      let m := (s0.readReg64 .x3).toNat
      let tl := g.ctx.tl
      let pt := k.stream g.ctx.key g.nonce (g.io.x.take (n - tl))
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      match ctxOpenErr k g m with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ g.io.post (zeros m ++ g.io.o.drop m) ∗ (s0.readReg64 .x2 ↦ₛ zeros 8) ∗
          libPushed Rep env g.q e
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ g.io.post (pt ++ g.io.o.drop (n - tl)) ∗
          (s0.readReg64 .x2 ↦ₛ leN 8 (n - tl)) ∗ libState Rep env g.q }
  (fun g s0 _ => g.q = none ∧ (ctxOpenErr k g (s0.readReg64 .x3).toNat).isSome)

/-- Contract of `EVP_AEAD_CTX_seal_scatter(ctx, out, out_tag, out_tag_len, max_out_tag_len, nonce,
nonce_len, in, in_len, extra_in, extra_in_len, ad, ad_len)` (the last five on the stack) for `k`,
`Rep`, a frame of `fr` bytes, ghost `g` (`xs` the extra input, `tagBuf` the `max_out_tag_len` bytes at
`out_tag`; the extra input, the nonce and the AD each on its own or inside `out`, read
as on entry (`scatterRegions`; `aead.h` forbids only aliasing of `out_tag` and partial aliasing of `in`
and `out`)): it returns 1 with `k`'s ciphertext of `in | extra_in` cut after `in_len` bytes, the first part at
`out`, the rest followed by the first `tl` bytes of the tag at `out_tag` (the rest of `out_tag` kept),
and `extra_in_len + tl` at `out_tag_len`; or, when `ctxScatterErr` names an error (`out_tag` shorter
than the extra input, the input and output overlapping, or `sealErr`), 0 with `out` (`in_len` bytes)
and `out_tag` zero, 0 at `out_tag_len`, that error pushed; or, in that case and when the thread has no
error state yet, the process ends for lack of memory. -/
def ctxSealScatterSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec OneG :=
  Spec.allowOomWhen
  { pre := fun g s0 =>
      let n := g.io.x.length
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x7 ∧
        g.io.out = s0.readReg64 .x1 ∧ g.io.chk = n ∧ g.io.o.length = n ∧
        (s0.readReg64 .x4).toNat = g.tagBuf.length ∧ (s0.readReg64 .x6).toNat = g.nonce.length ∧
        g.lenCell.length = 8⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
      (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      wordsAt s0.sp [BitVec.ofNat 64 n, g.xAddr, BitVec.ofNat 64 g.xs.length, g.adAddr,
        BitVec.ofNat 64 g.ad.length] ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗ argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun g s0 sf =>
      let n := g.io.x.length
      let e := g.xs.length
      let tl := g.ctx.tl
      let (ct, tag) := k.encrypt g.ctx.key g.nonce g.ad (g.io.x ++ g.xs)
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗
      wordsAt s0.sp [BitVec.ofNat 64 n, g.xAddr, BitVec.ofNat 64 e, g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      match ctxScatterErr k g with
      | some c =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ g.io.post (zeros n) ∗ (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
          (s0.readReg64 .x3 ↦ₛ zeros 8) ∗ libPushed Rep env g.q c
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ g.io.post (ct.take n) ∗
          (s0.readReg64 .x2 ↦ₛ (ct.drop n ++ tag.take tl ++ g.tagBuf.drop (e + tl))) ∗
          (s0.readReg64 .x3 ↦ₛ leN 8 (e + tl)) ∗ libState Rep env g.q }
  (fun g _ _ => g.q = none ∧ (ctxScatterErr k g).isSome)

/-- Contract of `EVP_AEAD_CTX_open_gather(ctx, out, nonce, nonce_len, in, in_len, in_tag, in_tag_len,
ad, ad_len)` (`ad`, `ad_len` on the stack) for `k`, `Rep`, a frame of `fr` bytes, ghost `g` (`xs` the
tag at `in_tag`, on its own (`xAt`, with no region to lie inside); the nonce and the AD each on its own or inside `out`, read as on entry): it returns 1 with `k`'s
decryption at `out` when `xs` is the first `tl` bytes of `k`'s tag; otherwise (`ctxGatherErr`) 0 with
`out` zero and `CIPHER_R_UNSUPPORTED_TAG_SIZE` (a tag over 320 bytes),
`CIPHER_R_OUTPUT_ALIASES_INPUT`, the error of `openErr`, or `CIPHER_R_BAD_DECRYPT` pushed; or, in that
case and when the thread has no error state yet, the process ends for lack of memory. -/
def ctxOpenGatherSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec OneG :=
  Spec.allowOomWhen
  { pre := fun g s0 =>
      let n := g.io.x.length
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x4 ∧
        g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x5).toNat = n ∧ g.io.chk = n ∧ g.io.o.length = n ∧
        (s0.readReg64 .x3).toNat = g.nonce.length ∧ s0.readReg64 .x6 = g.xAddr ∧
        (s0.readReg64 .x7).toNat = g.xs.length⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗
      argPre g.xAt s0 [] g.xAddr g.xs ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun g s0 sf =>
      let pt := k.stream g.ctx.key g.nonce g.io.x
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      argPost g.xAt g.xAddr g.xs ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      match ctxGatherErr k g with
      | some e => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ g.io.post (zeros g.io.x.length) ∗ libPushed Rep env g.q e
      | none => ⌜sf.readReg32 .x0 = 1#32⌝ ∗ g.io.post pt ∗ libState Rep env g.q }
  (fun g _ _ => g.q = none ∧ (ctxGatherErr k g).isSome)

/-- The error `EVP_AEAD_CTX_sealv` pushes for the context `x` and `g`, if any. -/
def ctxSealvErr (k : Kind) (x : CtxG) (g : VecG) : Option (BitVec 32) :=
  if ¬ g.Sized then some eTooLarge
  else if g.vs.any (·.mode = .overlap) then some eOutputAliasesInput
  else sealErr k g.tagBuf.length x.tl g.nonce.length (inputs g.vs).length

/-- Contract of `EVP_AEAD_CTX_sealv(ctx, iovec, num_iovec, out_tag, out_tag_len, max_out_tag_len,
nonce, nonce_len, aadvec, num_aadvec)` (the last two on the stack) for `k`, `Rep`, a frame of `fr`
bytes, ghost `(x, g)` (the nonce and the AAD on their own, as `aead.h` asks): it returns 1 with `k`'s
ciphertext of the concatenated inputs in the outputs (cut like the inputs), the first `tl` bytes of
the tag at `out_tag` (the rest kept), and `tl` at `out_tag_len`; or, when `ctxSealvErr` names an error
(the input or AAD lengths adding up to `2^64` or more, an iovec's input and output overlapping, or
`sealErr`), 0 with every output and `out_tag` zero, 0 at
`out_tag_len`, that error pushed; or, in that case and when the thread has no error state yet, the
process ends for lack of memory. -/
def ctxSealvSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × VecG) :=
  Spec.allowOomWhen
  { pre := fun (x, g) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.tagBuf.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.nonce.length⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      iovecsPre g.vs ∗ aadPre s0 [] g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x4 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 [] (s0.readReg64 .x6) g.nonce ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (x, g) s0 sf =>
      let (ct, tag) := k.encrypt x.key g.nonce (aadOf g.as) (inputs g.vs)
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 fr ∗
      match ctxSealvErr k x g with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (zerosLike g.vs) ∗
          (s0.readReg64 .x3 ↦ₛ zeros g.tagBuf.length) ∗ (s0.readReg64 .x4 ↦ₛ zeros 8) ∗
          libPushed Rep env g.q e
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ iovecsPost g.vs (cutLike g.vs ct) ∗
          (s0.readReg64 .x3 ↦ₛ (tag.take x.tl ++ g.tagBuf.drop x.tl)) ∗ (s0.readReg64 .x4 ↦ₛ leN 8 x.tl) ∗
          libState Rep env g.q }
  (fun (x, g) _ _ => g.q = none ∧ (ctxSealvErr k x g).isSome)

/-- The error `EVP_AEAD_CTX_openv_detached` pushes for the context `x` and `g`, if any. -/
def ctxOpenvDetErr (k : Kind) (x : CtxG) (g : VecG) : Option (BitVec 32) :=
  let ct := inputs g.vs
  if ¬ g.Sized then some eTooLarge
  else if 320 < g.tagBuf.length then some eUnsupportedTagSize
  else if g.vs.any (·.mode = .overlap) then some eOutputAliasesInput
  else match openErr k x.tl g.nonce.length g.tagBuf.length ct.length with
    | some e => some e
    | none => if (k.tag x.key g.nonce (aadOf g.as) ct).take x.tl = g.tagBuf then none else some eBadDecrypt

/-- Contract of `EVP_AEAD_CTX_openv_detached(ctx, iovec, num_iovec, nonce, nonce_len, in_tag,
in_tag_len, aadvec, num_aadvec)` (`num_aadvec` on the stack) for `k`, `Rep`, a frame of `fr` bytes,
ghost `(x, g)` (`tagBuf` the tag at `in_tag`; the nonce and the AAD on their own): it returns 1 with
`k`'s decryption of the concatenated inputs in the outputs when `tagBuf` is the first `tl` bytes of the
tag; otherwise (`ctxOpenvDetErr`) 0 with every output zero and `CIPHER_R_TOO_LARGE` (the input or AAD
lengths adding up to `2^64` or more), `CIPHER_R_UNSUPPORTED_TAG_SIZE`,
`CIPHER_R_OUTPUT_ALIASES_INPUT`, the error of `openErr`, or `CIPHER_R_BAD_DECRYPT` pushed; or, in that
case and when the thread has no error state yet, the process ends for lack of memory. -/
def ctxOpenvDetachedSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × VecG) :=
  Spec.allowOomWhen
  { pre := fun (x, g) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x4).toNat = g.nonce.length ∧ (s0.readReg64 .x6).toNat = g.tagBuf.length⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      wordsAt s0.sp [BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x7) g.vs g.as ∗
      iovecsPre g.vs ∗ aadPre s0 [] g.as ∗ argPre g.nonceAt s0 [] (s0.readReg64 .x3) g.nonce ∗
      bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (x, g) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗ wordsAt s0.sp [BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x7) g.vs g.as ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗ bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
      frame s0 fr ∗
      match ctxOpenvDetErr k x g with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (zerosLike g.vs) ∗ libPushed Rep env g.q e
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ iovecsPost g.vs (cutLike g.vs (k.stream x.key g.nonce (inputs g.vs))) ∗
          libState Rep env g.q }
  (fun (x, g) _ _ => g.q = none ∧ (ctxOpenvDetErr k x g).isSome)

/-- The outputs of `EVP_AEAD_CTX_openv` after a successful call on the iovecs `vs` whose first `keep`
input bytes are the ciphertext: each output gets the decryption `pt` of its part of the ciphertext,
its bytes behind the ciphertext kept. -/
def openvOuts (vs : List IoBuf) (keep : Nat) (pt : List (BitVec 8)) : List (List (BitVec 8)) :=
  (vs.foldl (fun (acc : List (List (BitVec 8)) × Nat) v =>
    let kept := min v.x.length (keep - acc.2)
    (acc.1 ++ [(pt.drop acc.2).take kept ++ v.o.drop kept], acc.2 + v.x.length)) ([], 0)).1

/-- The error `EVP_AEAD_CTX_openv` pushes for the context `x` and `g`, if any (its allocation aside):
the concatenated inputs are a ciphertext followed by a `tl`-byte tag. -/
def ctxOpenvErr (k : Kind) (x : CtxG) (g : VecG) : Option (BitVec 32) :=
  let all := inputs g.vs
  let keep := all.length - x.tl
  if ¬ g.Sized then some eTooLarge
  else if g.vs.any (·.mode = .overlap) then some eOutputAliasesInput
  else if all.length < x.tl then some eBadDecrypt
  else match openErr k x.tl g.nonce.length x.tl keep with
    | some e => some e
    | none =>
      if (k.tag x.key g.nonce (aadOf g.as) (all.take keep)).take x.tl = all.drop keep then none
      else some eBadDecrypt

/-- `EVP_AEAD_CTX_openv` copies the iovec array to the heap: lengths within `SIZE_MAX` (`VecG.Sized`),
more than 16 iovecs, none overlapping. -/
def OpenvAllocates (g : VecG) : Prop :=
  g.Sized ∧ 16 < g.vs.length ∧ ¬ g.vs.any (·.mode = .overlap)

/-- Contract of `EVP_AEAD_CTX_openv(ctx, iovec, num_iovec, out_total_bytes, nonce, nonce_len, aadvec,
num_aadvec)` for `k`, `Rep`, a frame of `fr` bytes, ghost `(x, g)` (the nonce and the AAD on their
own): the concatenated inputs are a ciphertext followed by a `tl`-byte tag; it returns 1 with `k`'s
decryption in the outputs (each output up to the end of the ciphertext; the rest kept) and the
ciphertext's length at `out_total_bytes` when the tag is the first `tl` bytes of `k`'s tag; otherwise
(`ctxOpenvErr`) 0 with every output zero, 0 at `out_total_bytes`, and `CIPHER_R_TOO_LARGE` (the input or
AAD lengths adding up to `2^64` or more), `CIPHER_R_OUTPUT_ALIASES_INPUT`,
`CIPHER_R_BAD_DECRYPT` (fewer than `tl` input bytes, or a wrong tag) or the error of `openErr` pushed;
when the iovec array is copied (`OpenvAllocates`) and the C library is not reliable, also 0 with
`ERR_R_MALLOC_FAILURE` pushed when the copy cannot be allocated; or, when the array is copied, or the
call fails and the thread has no error state yet, the process ends for lack of memory. -/
def ctxOpenvSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × VecG) :=
  Spec.allowOomWhen
  { pre := fun (x, g) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.nonce.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.as.length⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x6) g.vs g.as ∗
      iovecsPre g.vs ∗ aadPre s0 [] g.as ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 [] (s0.readReg64 .x4) g.nonce ∗ libState Rep env g.q ∗ frame s0 fr
    post := fun (x, g) s0 sf =>
      let all := inputs g.vs
      let keep := all.length - x.tl
      let pt := k.stream x.key g.nonce (all.take keep)
      let fail (e : BitVec 32) : SepProp :=
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (zerosLike g.vs) ∗ (s0.readReg64 .x3 ↦ₛ zeros 8) ∗
          libPushed Rep env g.q e
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x6) g.vs g.as ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ frame s0 fr ∗
      ∃∗ allocOk : Bool,
        ⌜allocOk = false → env.reliable = false ∧ OpenvAllocates g⌝ ∗
        if !allocOk then fail eMallocFailure
        else match ctxOpenvErr k x g with
          | some e => fail e
          | none =>
            ⌜sf.readReg32 .x0 = 1#32⌝ ∗ iovecsPost g.vs (openvOuts g.vs keep pt) ∗
              (s0.readReg64 .x3 ↦ₛ leN 8 keep) ∗ libState Rep env g.q }
  (fun (x, g) _ _ => OpenvAllocates g ∨ (g.q = none ∧ (ctxOpenvErr k x g).isSome))

/-! ## The goals -/

/-- The stack frames of the contracts, by the function's C name: the deepest stack each function uses
below its entry `sp`, read off the code (every call made with the function's whole frame allocated,
a hook's 4096 bytes included, every path counted), the others 0. -/
def fr : String → Nat
  | "EVP_AEAD_CTX_zero" => 4096
  | "EVP_AEAD_CTX_new" => 4352
  | "EVP_AEAD_CTX_init" => 4304
  | "EVP_AEAD_CTX_init_with_direction" => 4304
  | "EVP_AEAD_CTX_free" => 4128
  | "EVP_AEAD_CTX_cleanup" => 32
  | "EVP_AEAD_CTX_seal" => 5632
  | "EVP_AEAD_CTX_open" => 6144
  | "EVP_AEAD_CTX_seal_scatter" => 5664
  | "EVP_AEAD_CTX_open_gather" => 5584
  | "EVP_AEAD_CTX_sealv" => 5520
  | "EVP_AEAD_CTX_openv_detached" => 5488
  | "EVP_AEAD_CTX_openv" => 6048
  | "EVP_AEAD_CTX_get_iv" => 4272
  | "EVP_AEAD_CTX_tag_len" => 4288
  | "ERR_get_error" => 4240
  | "ERR_clear_error" => 4224
  | "ERR_put_error" => 4256
  | "OPENSSL_malloc" => 4288
  | "OPENSSL_free" => 4128
  | "CRYPTO_get_thread_local" => 4128
  | "CRYPTO_set_thread_local" => 4192
  | "thread_local_init" => 4112
  | "chacha20_poly1305_sealv" => 5264
  | "chacha20_poly1305_openv_detached" => 5264
  | "aead_xchacha20_poly1305_sealv" => 5440
  | "aead_xchacha20_poly1305_openv_detached" => 5424
  | "CRYPTO_poly1305_update" => 4192
  | "CRYPTO_poly1305_finish" => 4176
  | "CRYPTO_chacha_20" => 400
  | "ChaCha20_ctr32_nohw" => 160
  | "ChaCha20_ctr32_neon" => 288
  | "CRYPTO_hchacha20" => 48
  | "chacha20_poly1305_seal" => 80
  | "chacha20_poly1305_open" => 80
  | _ => 0

/-- The 23 public functions of `k` (its own `EVP_aead_*` getter, the generic `EVP_AEAD_*` functions
on its table and contexts, and the error queue's readers) meet their contracts for `Rep`: the seal
and open family with the addresses its preconditions own or read below `2^48` (its alias check adds
lengths to pointers, and the assembly kernels compare lengths with signed branches), the others at
any address. Every judgment quantifies over environments with a reliable C library and without, so
this states both forms: under any C library meeting the shared contracts, and, under a reliable one,
without the branches only its failures reach. -/
def ApiOk (k : Kind) (Rep : LibRep) : Prop :=
  publicOkAll (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
    (getAeadSpec k) ∧
  publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k 32) ∧
  publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k k.nonceLen) ∧
  publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k 16) ∧
  publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k 16) ∧
  publicOkAll "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
  publicOkAll "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") Rep k) ∧
  publicOkAll "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free")) ∧
  publicOkAll "EVP_AEAD_CTX_init" (ctxInitSpec (fr "EVP_AEAD_CTX_init") Rep k) ∧
  publicOkAll "EVP_AEAD_CTX_init_with_direction" (ctxInitSpec (fr "EVP_AEAD_CTX_init_with_direction") Rep k) ∧
  publicOkAll "EVP_AEAD_CTX_cleanup" (ctxCleanupSpec (fr "EVP_AEAD_CTX_cleanup")) ∧
  publicOk "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") Rep k) ∧
  publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") Rep k) ∧
  publicOk "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") Rep k) ∧
  publicOk "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") Rep k) ∧
  publicOk "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") Rep k) ∧
  publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") Rep k) ∧
  publicOk "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") Rep k) ∧
  publicOkAll "EVP_AEAD_CTX_aead" ctxAeadSpec ∧
  publicOkAll "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") Rep k) ∧
  publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") Rep k) ∧
  publicOkAll "ERR_get_error" (getErrorSpec (fr "ERR_get_error") Rep) ∧
  publicOkAll "ERR_clear_error" (clearErrorSpec (fr "ERR_clear_error") Rep)

/-- `Rep` holds of the load image of the writable data objects together with the C library's capacity
for one more thread-specific data key (`keyFree`, which the first push or error-queue read spends on
the library's key), with no error state, for every environment. -/
def InitOk (Rep : LibRep) : Prop :=
  ∀ env : LibEnv, bssInit env.pl ∗ env.T.keyFree ⊢ Rep env none

/-- The hook `name` can succeed for `spec` with ghost `x`: from some running state at its entry, with
an aligned stack pointer, whose memory meets `spec`'s precondition for `x` next to the library's load
image (`bssInit`), the hook returns normally (the process still running, so not out of memory) with
`ok` holding of the state it returns. -/
def HookCanSucceed {α : Type} (pl : Placement) (externs : String → Option (State → State))
    (name : String) (spec : Spec α) (x : α) (ok : State → Prop) : Prop :=
  ∃ (f : State → State) (s0 : State), externs name = some f ∧ s0.status = .Running ∧
    s0.spAligned = true ∧ (s0.mem ⊨ spec.pre x s0 ∗ bssInit pl) ∧ (f s0).status = .Running ∧ ok (f s0)

/-- The C library of `env` and `externs` is a working one: `malloc(n)` and `calloc(1, n)` can return
a block for every `n` from 1 to 65,536, `pthread_key_create` can create a key, `pthread_setspecific`
can set a value (`NULL` to a nonzero one) and `pthread_mutex_lock` can lock a mutex. Without this, a C
library whose allocator pool or thread-specific data can never be owned, or whose calls always fail,
would meet every hook contract, and the success paths of the contracts would be about nothing. -/
def LibcWorks (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  (∀ n : Nat, 1 ≤ n → n ≤ 65536 →
    (∃ e, HookCanSucceed env.pl externs "malloc" (Libc.mallocSpec env.A env.ea) (n, e)
      (fun sf => sf.readReg64 .x0 ≠ 0#64)) ∧
    (∃ e, HookCanSucceed env.pl externs "calloc" (Libc.callocSpec env.A env.ea) (1, n, e)
      (fun sf => sf.readReg64 .x0 ≠ 0#64))) ∧
  (∃ g, HookCanSucceed env.pl externs "pthread_key_create" (Libc.keyCreateFreeSpec env.T) g
    (fun sf => sf.readReg32 .x0 = 0#32)) ∧
  (∃ k d v', v' ≠ 0#64 ∧ HookCanSucceed env.pl externs "pthread_setspecific" (Libc.setSpecificSpec env.T.toPthread)
    (k, d, 0#64, v') (fun sf => sf.readReg32 .x0 = 0#32)) ∧
  (∃ m, HookCanSucceed env.pl externs "pthread_mutex_lock" (Libc.mutexLockSpec env.T.toPthread) m
    (fun sf => sf.readReg32 .x0 = 0#32))

/-- The contracts' hypotheses can hold together, for a working and reliable C library: some CPU,
environment with `reliable` set, and hooks satisfy `EnvOk` (so the no-fail contracts too) and
`LibcWorks`. The same CPU, placement and hooks then satisfy `EnvOk` for the environment with `reliable`
cleared, which asks less. -/
def NonVacuous : Prop :=
  ∃ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)),
    env.reliable = true ∧ EnvOk cpu env externs ∧ LibcWorks env externs

/-- The goal: the hypotheses are satisfiable, and one representation of the library state, satisfied by
the load image, is kept by all the public functions of both AEADs, which meet their contracts, with any C
library meeting the shared contracts and, without its failure branches, with a reliable one. One
representation for both, so a program may call either AEAD's functions and the error-queue readers in
any order. -/
def GoalOk : Prop :=
  NonVacuous ∧ ∃ Rep : LibRep, InitOk Rep ∧ ApiOk .chacha Rep ∧ ApiOk .xchacha Rep

end ChachaPolyBoringsslV2



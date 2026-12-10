-- Prove2me | Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
-- name    : AeadNoLeaksBoringssl_Spec
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-08T22:56:11.290381+00:00
-- url     : https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2
-- title:
--   Allocation contracts of BoringSSL's ChaCha20-Poly1305 EVP_AEAD API on AArch64
-- statement:
--   The hypotheses, judgments, library-state representation and contracts of the mission, on the semantics with CPU features (`Arm64.V2.Step Arm64.V2.isa cpu`), for the library `bsslAeadLib` (bundle [`ChachaPolyBoringssl_AeadPlacedObj`](https://prove2.me/theorems/812097b1-f91c-5961-aa96-d993d0c7f38c)) with the C allocator of bundle [`Libc_AllocLog`](https://prove2.me/theorems/6741e498-0d07-5519-b205-7e5ecaccb755). The argument shapes (contexts `CtxOk`, buffers `IoBuf`, `ArgAt`, iovecs `VecG`, single-buffer calls `OneG`, `CtxG`, the library's symbols, `ErrBytesOk`, `HookCanSucceed`) are imported from bundle [`ChachaPolyBoringssl_AeadSpecV2`](https://prove2.me/theorems/2ee4e36a-7c4a-58a2-ab23-0bcb6fc382e7); `VecG` and `OneG` carry a field `q` (an error queue) that no contract here uses.
--   - **Environment.** `LibEnv`: a placement `pl`, the allocator `A` (`Libc.AllocLog.Allocator`), the threads interface `T` (`Libc.PthreadKeys`), the address `ea` of the calling thread's `errno`, and a flag `reliable`. `EnvOk cpu env externs`: the CPU reports FP and Advanced SIMD; `lib.Placeable env.pl`; `Link.PlacedLib.LinkOk`; `OPENSSL_memory_alloc` and `OPENSSL_memory_free` undefined (the build does not define `BORINGSSL_DETECT_SDALLOCX`, so `OPENSSL_free`'s `sdallocx` is the constant “`static void (*const sdallocx)(void *ptr, size_t size, int flags) = nullptr;`” and the object has no such symbol); `T.mutexBytes = 40`; `HooksOk`: `malloc`, `calloc`, `free` meet `Libc_AllocLog`'s contracts for `A` and `ea`, and every other hook (`memset`, `memmove`, `__errno_location`, `pthread_once` on the library's own once object and routine with that routine's effect `onceP` to `onceQ`, `pthread_key_create`, `pthread_getspecific`, `pthread_setspecific`, `pthread_mutex_lock`, `pthread_mutex_unlock`) meets its shared contract and leaves the trace unchanged (`Spec.keepsTrace`); and, when `env.reliable`, `ReliableHooks`: `pthread_key_create`, `pthread_setspecific` and `pthread_mutex_lock` return 0. Whether an allocation succeeds is governed by `A.fits`, not by `reliable`.
--   - **Judgments.** `codeOk entry spec`: for every CPU, environment and hooks with `EnvOk`, `Arm64.V2.subroutine_ok` at `entry env.pl` for `spec cpu env`, with the library's read-only data lent and handed back (`withData`) and every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`); `codeOkAll` without the bound; `internalOk`/`internalOkAll` add that the name is a symbol of the text block, `publicOk`/`publicOkAll` that it is exported.
--   - **The library's blocks.** `TlBlocks`: the heap blocks the library holds for the calling thread, `none`, `array a` (the 40-byte thread-local array at $a$) or `both a e` (the array and the 400-byte error state at $e$), with their `blocks`, `arrayAddr` and `errAddr` (`NULL` when absent), `hasState`, `missing` (the requests creating the error state makes: 400 then, without an array, 40), and the order `Le` (blocks only added). `tsdView env o made`: what the C library's thread-specific data shows of the library: when the key was created (`made`), `g_thread_local_key_created` holds 1, `g_thread_local_key` a key with destructor `thread_local_destructor`, and the thread's value for it is the array's address (`NULL` without one); otherwise the flag holds 0, the key cell is unspecified and there is no block. `LibRep`: a representation `Rep env o made` of the rest of the library state; `libState Rep env o L` is, for some `made`, `Rep env o made`, `tsdView env o made`, the allocator's pool after the log $L$ and the thread's `errno`. So every contract states the key's value, the argument the destructor gets at thread exit.
--   - **The log clause.** `Growth` (`keep`, `grow`, `create`, `createAfter ns`) and `libAfter Rep env gr o lost gained s0 sf`: after the call the library holds blocks `o'` (equal to `o` for `keep`, at least `o` for `grow`; for `create` also, with a reliable threads interface and room for `o.missing` (`FitsSeq`), an error state; for `createAfter ns` the same with the room counted after the requests `ns` the call makes before it pushes its error), and the trace has grown by allocator events that, replayed from `o`'s blocks and the blocks `lost` the caller handed in, leave exactly `o'`'s blocks and the blocks `gained` handed to the caller (`LogsNet`). `NoRoom env s0 ns`: the requests `ns` do not all fit after the log of `s0`.
--   - **Concrete representation.** `repC = tlRest`: the destructor table and its lock of `thread_pthread.cc`, and the once flag: without blocks and without the key, fresh (the once flag zero) or after key creation failed (only when `reliable` is false), with the capacity for a key; without blocks and with the key, the once flag done; with blocks, the array, and with an error state the state in the array's first slot (`errState`: a 400-byte block whose bytes satisfy `ErrBytesOk`). `tlState env o` is `tlRest` and `tsdView` for some `made`.
--   - **Contracts.** `tliSpec` (`thread_local_init`), `getTlSpec`, `setTlSpec`, `errFreeSpec`, `exitSpec` (`thread_local_destructor`, at thread exit, entered with `tsdExit`: the view with the key's value already reset to `NULL`, as POSIX does before calling the destructor), `putErrorSpec`, `errQueueSpec` (`ERR_get_error`, `ERR_clear_error`), `opensslMallocSpec`, `opensslFreeSpec` (`opensslBlock`: an `OPENSSL_malloc` block, the `malloc` block of $n + 8$ bytes at $p - 8$ holding $n$ in its first 8 bytes), and for the public API `getAeadSpec`, `aeadQuerySpec`, `ctxZeroSpec`, `ctxInitSpec`, `ctxCleanupSpec`, `ctxNewSpec`, `ctxFreeSpec`, `ctxAeadSpec`, `ctxGetIvSpec`, `ctxTagLenSpec`, `ctxSealSpec`, `ctxOpenSpec`, `ctxSealScatterSpec`, `ctxOpenGatherSpec`, `ctxSealvSpec`, `ctxOpenvDetachedSpec`, `ctxOpenvSpec` (`OpenvAllocates`, `openvCopy`: more than 16 iovecs, none overlapping, are copied to a heap block freed within the call). Functions that cannot allocate keep the trace unchanged; the others carry `libAfter`. Ending the process for lack of memory is admitted only under `NoRoom` for the requests the call can make. Each owns its stack frame, `fr` of the function's name (those of `ChachaPolyBoringsslV2.fr`, and 4,192 bytes for `thread_local_destructor`, 4,128 for `err_state_free`).
--   - **Goal.** `ApiOk k Rep` (the 21 `EVP_*` functions of AEAD $k$: its getter and the functions on its table and contexts), `CommonOk Rep` (`ERR_get_error`, `ERR_clear_error`, `ERR_put_error`, `OPENSSL_malloc`, `OPENSSL_free`, and `thread_local_destructor` with `exitSpec`), `InitOk Rep` (the load image of the writable data with `T.keyFree` is `Rep env .none false` next to `tsdView env .none false`), `LibcWorks` (logs of at most 1,024 events whose allocations and the request total at most 65,536 bytes fit; `malloc(584)` can succeed on an empty log; key creation, `setspecific` and locking can succeed), `NonVacuous`, `GoalOk` $=$ `NonVacuous` $\wedge\ \exists$ `Rep`, `InitOk` $\wedge$ `CommonOk` $\wedge$ `ApiOk .chacha` $\wedge$ `ApiOk .xchacha`.
--   - **Calls in sequence.** `Call` (the library's blocks before and after, the blocks handed in and out, the events), `Call.Ok` (`NetLog` of the call's events), `RunOk o C cs C'`: the calls `cs` in order, each from the blocks the previous one left, meeting `Call.Ok`, handing in blocks the caller holds and allocating at no address the caller still holds, ending with no library block.
--
--   Source: POSIX.1-2024, `pthread_key_create()`: “Upon key creation, the value NULL shall be associated with the new key in all active threads.” and “At thread exit, if a key value has a non-NULL destructor pointer, and the thread has a non-NULL value associated with that key, the value of the key is set to NULL, and then the function pointed to is called with the previously associated value as its sole argument.” `include/openssl/aead.h`: “EVP_AEAD_CTX_free calls `EVP_AEAD_CTX_cleanup` and `OPENSSL_free` on `ctx`.”; “EVP_AEAD_CTX_zero sets an uninitialized `ctx` to the zero state.”; “EVP_AEAD_CTX_init initializes `ctx` for the given AEAD algorithm.”; “EVP_AEAD_CTX_cleanup frees any data allocated by `ctx`.” `include/openssl/mem.h`: “OPENSSL_malloc is similar to a regular `malloc`, but allocates additional private data.”; “OPENSSL_free does nothing if `ptr` is NULL. Otherwise it zeros out the memory allocated at `ptr` and frees it along with the private data. It must only be used on `ptr` values obtained from `OPENSSL_malloc`” `crypto/err/err.cc`: “ERR_STATE contains the per-thread, error queue.” `crypto/thread_pthread.cc`: “thread_local_destructor is called when a thread exits. It releases thread local data for that thread only.”; the thread-local array, “`pointers = reinterpret_cast<void **>( malloc(sizeof(void *) * NUM_OPENSSL_THREAD_LOCALS));`”; `crypto/err/err.cc`, `err_get_state`, “`state = reinterpret_cast<ERR_STATE *>(malloc(sizeof(ERR_STATE)));`”; `include/openssl/aead.h`: “EVP_AEAD_CTX_new allocates an `EVP_AEAD_CTX`, calls `EVP_AEAD_CTX_init` and returns the `EVP_AEAD_CTX`, or NULL on error.”
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, include/openssl/err.h, include/openssl/mem.h, crypto/mem.cc, crypto/err/err.cc (err_get_state, err_state_free), crypto/thread_pthread.cc (thread-local array and thread_local_destructor), crypto/fipsmodule/cipher/aead.cc.inc (EVP_AEAD_CTX_new, _free, _openv)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_67.hex_41.Def_Libc_AllocLog

/-!
# Allocation contracts of BoringSSL's ChaCha20-Poly1305 `EVP_AEAD` API on AArch64

The library is `bsslAeadLib` (bundle `ChachaPolyBoringssl_AeadPlacedObj`), the semantics
`Arm64.V2.Step Arm64.V2.isa cpu` on any CPU reporting FP and Advanced SIMD. The C allocator's contracts are
those of bundle `Libc_AllocLog`: `malloc`, `calloc` and `free` record their events in the execution trace,
and every other hook leaves the trace alone (`Spec.keepsTrace`).

The contracts state what each function allocates and frees: on a normal return the trace has grown by
allocator events only (`Libc.AllocLog.LogsNet`), and these, replayed from the blocks the library holds for
the calling thread and the blocks the caller handed in, leave exactly the blocks the library holds after the
call and the blocks handed back to the caller. They state the memory each function reads and writes and
keep a context usable for the next call, and they state no ciphertext, tag or error code.

The argument shapes (contexts, buffers, iovecs, the library's symbols and data) are those of bundle
`ChachaPolyBoringssl_AeadSpecV2`.
-/

namespace AeadNoLeaksBoringssl

open Arm64 Arm64.Obj Libc.AllocLog
open ChachaPolyBoringsslV2 (leN zeros bytesIn wordsAt lib Kind withData frame onceSym keyCreatedSym keySym
  destructorsSym lockSym bssInit addr tliSym tldSym errFreeSym CpuOk ctxSize CtxOk AeadPtrOk effTagLen
  initErr IoBuf ArgAt argPre argPost AadChunk iovecsPre aadPre aadPost arraysPre inputs VecG OneG CtxG
  outRegionLen ErrBytesOk HookCanSucceed)

/-! ## The environment -/

/-- What the contracts are stated over, besides the CPU: the placement, the C library's allocator (with
an allocation log), its threads interface, the address of the calling thread's `errno`, and whether the
threads interface is taken to be reliable (`pthread_key_create`, `pthread_setspecific` and
`pthread_mutex_lock` never fail; `ReliableHooks`). -/
structure LibEnv where
  pl : Placement
  A : Libc.AllocLog.Allocator
  T : Libc.PthreadKeys
  ea : BitVec 64
  reliable : Bool

/-- What `thread_local_init` needs: the cells `g_thread_local_key_created` and `g_thread_local_key`, and
the C library's capacity for one more thread-specific data key. -/
def onceP (env : LibEnv) : SepProp :=
  memRegion (env.pl.ρ keyCreatedSym) 4 ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree

/-- What `thread_local_init` leaves: either `g_thread_local_key_created = 1` and a key `k` in
`g_thread_local_key` created with destructor `thread_local_destructor` and the value `NULL` for the
calling thread, or, only when the threads interface is not reliable, `g_thread_local_key_created = 0`, the
key cell unspecified and the capacity for a key still there. -/
def onceQ (env : LibEnv) : SepProp :=
  let pl := env.pl
  ∃∗ ok : Bool,
    if ok then
      (pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
        ∃∗ k : BitVec 32, (pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr pl tldSym) 0#64
    else ⌜env.reliable = false⌝ ∗ (pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (pl.ρ keySym) 4 ∗ env.T.keyFree

/-- `Libc.onceSpec env.T.toPthread P Q` on the calls the library makes: `o = g_thread_local_init_once` and
the routine `thread_local_init`, `P = onceP env`, `Q = onceQ env`. -/
def onceHookSpec (env : LibEnv) : Spec (BitVec 64 × BitVec 64 × Bool) :=
  let pl := env.pl
  let s := Libc.onceSpec env.T.toPthread (onceP env) (onceQ env)
  { s with pre := fun g s0 => ⌜g.1 = pl.ρ onceSym ∧ g.2.1 = addr pl tliSym⌝ ∗ s.pre g s0 }

/-- The hooks `externs` call functions meeting the shared contracts for the allocator, threads interface
and `errno` of `env`: `malloc`, `calloc`, `free` (`Libc_AllocLog`); and, each also leaving the trace
unchanged (`Spec.keepsTrace`), `memset` (`cryptoMemsetSpec`), `memmove` (`cryptoMemcpySpec`,
`cryptoMemcpyROSpec`, `cryptoMemmoveSpec`), `__errno_location` (`Libc_Malloc`), `pthread_once` on the
library's own `pthread_once_t` and routine (`onceHookSpec`), `pthread_key_create` (`Libc_PthreadKeys`),
`pthread_getspecific`, `pthread_setspecific`, `pthread_mutex_lock`, `pthread_mutex_unlock`
(`Libc_Pthread`). -/
def HooksOk (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  HookSat externs "memset" VerifiedLibraries.Musl.cryptoMemsetSpec.keepsTrace ∧
  HookSat externs "memmove" VerifiedLibraries.Musl.cryptoMemcpySpec.keepsTrace ∧
  HookSat externs "memmove" VerifiedLibraries.Musl.cryptoMemcpyROSpec.keepsTrace ∧
  HookSat externs "memmove" VerifiedLibraries.Musl.cryptoMemmoveSpec.keepsTrace ∧
  HookSat externs "malloc" (Libc.AllocLog.mallocSpec env.A env.ea) ∧
  HookSat externs "calloc" (Libc.AllocLog.callocSpec env.A env.ea) ∧
  HookSat externs "free" (Libc.AllocLog.freeSpec env.A) ∧
  HookSat externs "__errno_location" (Libc.errnoLocationSpec env.ea).keepsTrace ∧
  HookSat externs "pthread_once" (onceHookSpec env).keepsTrace ∧
  HookSat externs "pthread_key_create" (Libc.keyCreateFreeSpec env.T).keepsTrace ∧
  HookSat externs "pthread_getspecific" (Libc.getSpecificSpec env.T.toPthread).keepsTrace ∧
  HookSat externs "pthread_setspecific" (Libc.setSpecificSpec env.T.toPthread).keepsTrace ∧
  HookSat externs "pthread_mutex_lock" (Libc.mutexLockSpec env.T.toPthread).keepsTrace ∧
  HookSat externs "pthread_mutex_unlock" (Libc.mutexUnlockSpec env.T.toPthread).keepsTrace

/-- The threads interface is reliable: `pthread_key_create`, `pthread_setspecific` and
`pthread_mutex_lock` always return 0 (the shared no-fail contracts, leaving the trace unchanged). -/
def ReliableHooks (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  HookSat externs "pthread_key_create" (Libc.keyCreateFreeNoFailSpec env.T).keepsTrace ∧
  HookSat externs "pthread_setspecific" (Libc.setSpecificNoFailSpec env.T.toPthread).keepsTrace ∧
  HookSat externs "pthread_mutex_lock" (Libc.mutexLockNoFailSpec env.T.toPthread).keepsTrace

/-- The hypotheses every contract is stated under: the CPU reports FP and Advanced SIMD; the library is
`Placeable` under `env.pl` and laid out as a real link lays it out (`LinkOk`); the two weak references
`OPENSSL_memory_alloc` and `OPENSSL_memory_free` are left undefined; the threads interface is musl's
(40-byte mutexes, the size of `g_destructors_lock`); the hooks meet the shared contracts (`HooksOk`), and,
when `env.reliable`, the no-fail ones too (`ReliableHooks`). -/
def EnvOk (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  CpuOk cpu ∧ lib.Placeable env.pl ∧ Link.PlacedLib.LinkOk lib env.pl externs ∧
  env.pl.undefWeak "OPENSSL_memory_alloc" = true ∧ env.pl.undefWeak "OPENSSL_memory_free" = true ∧
  env.T.mutexBytes = 40 ∧ HooksOk env externs ∧ (env.reliable = true → ReliableHooks env externs)

/-- The judgment for the function at `entry`: for every CPU, environment and hooks with `EnvOk`,
`Arm64.V2.subroutine_ok` holds for the placed program at `entry env.pl`, for `spec cpu env` with the
read-only data lent (`withData`) and every address its precondition owns or reads below `2^48`. -/
def codeOk {α : Type} (entry : Placement → BitVec 64) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  ∀ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)), EnvOk cpu env externs →
    V2.subroutine_ok V2.isa cpu (lib.program env.pl externs) (entry env.pl)
      (UserSpace.Spec.within (withData env.pl (spec cpu env)))

/-- `codeOk` without the bound on addresses: the precondition may own or read bytes anywhere in the
64-bit address space. -/
def codeOkAll {α : Type} (entry : Placement → BitVec 64) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  ∀ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)), EnvOk cpu env externs →
    V2.subroutine_ok V2.isa cpu (lib.program env.pl externs) (entry env.pl) (withData env.pl (spec cpu env))

/-- `codeOk` at the block symbol `fnName`, a symbol of the text block. -/
def internalOk {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.text.symbols.map Prod.fst ∧ codeOk (fun pl => lib.fnAddr pl fnName) spec

/-- `codeOkAll` at the block symbol `fnName`, a symbol of the text block. -/
def internalOkAll {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.text.symbols.map Prod.fst ∧ codeOkAll (fun pl => lib.fnAddr pl fnName) spec

/-- `internalOk` for one of the library's exports. -/
def publicOk {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.exports ∧ internalOk fnName spec

/-- `internalOkAll` for one of the library's exports. -/
def publicOkAll {α : Type} (fnName : String) (spec : V2.Cpu → LibEnv → Spec α) : Prop :=
  fnName ∈ lib.exports ∧ internalOkAll fnName spec

/-! ## The blocks the library holds for a thread

The library allocates for a thread only its thread-local array (`malloc(40)`, five pointers, by
`CRYPTO_set_thread_local`) and its error state (`malloc(400)`, by `err_get_state`), and frees both when the
thread exits (`thread_local_destructor`). -/

/-- The size of a thread's thread-local array. -/
def arraySize : Nat := 40

/-- The size of a thread's error state (`ERR_STATE`). -/
def errStateSize : Nat := 400

/-- The blocks the library holds for the calling thread: none; the thread-local array at `a`; the array at
`a` and the error state at `e`. -/
inductive TlBlocks where
  | none
  | array (a : BitVec 64)
  | both (a e : BitVec 64)
  deriving DecidableEq, Repr

/-- The blocks of `o`, with their sizes. -/
def TlBlocks.blocks : TlBlocks → Blocks
  | .none => []
  | .array a => [(a, arraySize)]
  | .both a e => [(a, arraySize), (e, errStateSize)]

/-- The address of the thread-local array, `NULL` without one: the calling thread's value for the
library's thread-specific data key. -/
def TlBlocks.arrayAddr : TlBlocks → BitVec 64
  | .none => 0#64
  | .array a => a
  | .both a _ => a

/-- The address of the error state, `NULL` without one: the array's first slot. -/
def TlBlocks.errAddr : TlBlocks → BitVec 64
  | .both _ e => e
  | _ => 0#64

/-- The thread has an error state. -/
def TlBlocks.hasState : TlBlocks → Bool
  | .both _ _ => true
  | _ => false

/-- The requests the library makes to create what the thread lacks of an error state: 400 bytes for the
state, then 40 for the array if there is none. -/
def TlBlocks.missing : TlBlocks → List Nat
  | .none => [errStateSize, arraySize]
  | .array _ => [errStateSize]
  | .both _ _ => []

/-- The library holds no less after: `o'` keeps the blocks of `o` and may add the array or the error
state. -/
def TlBlocks.Le : TlBlocks → TlBlocks → Prop
  | .none, _ => True
  | .array a, o' => o' = .array a ∨ ∃ e, o' = .both a e
  | .both a e, o' => o' = .both a e

/-! ## The library state -/

/-- What the C library's thread-specific data shows of the library, with the blocks `o`: when the key was
created (`made`), `g_thread_local_key_created` holds 1, `g_thread_local_key` a key `k` with destructor
`thread_local_destructor`, and the calling thread's value for `k` holds `o`'s array, `NULL` without one;
otherwise `g_thread_local_key_created` holds 0, the 4 bytes of `g_thread_local_key` are unspecified, and
the library holds no block for the thread. -/
def tsdView (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  let pl := env.pl
  if made then
    (pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗
      ∃∗ k : BitVec 32, (pl.ρ keySym ↦₃₂ k) ∗ env.T.tsd k (addr pl tldSym) o.arrayAddr
  else ⌜o = .none⌝ ∗ (pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (pl.ρ keySym) 4

/-- A representation of the rest of the library's state for the calling thread, `Rep env o made`: the
library's writable data objects other than the two cells of `tsdView`, and what the library keeps through
the C library (the `pthread_once_t` once its routine has run, the capacity for a key while none was
created, the thread's array and error state), `o` the blocks the library holds for the thread and `made`
whether the key was created. -/
abbrev LibRep : Type := LibEnv → TlBlocks → Bool → SepProp

/-- The library state with the blocks `o`: for some `made`, the representation, the thread-specific data
view `tsdView`, the allocator's pool after the log `L`, and the calling thread's `errno` (some value). -/
def libState (Rep : LibRep) (env : LibEnv) (o : TlBlocks) (L : List AllocEv) : SepProp :=
  ∃∗ made : Bool, Rep env o made ∗ tsdView env o made ∗ env.A.pool L ∗ Libc.errnoAny env.ea

/-- How a call may change the library's blocks: not at all (`keep`); by adding to them (`grow`, a call
that may push an error and so create the error state); by adding to them, and, with a reliable threads
interface and room for the requests that creating the error state makes, ending with an error state
(`create`, a call that always looks the error state up); as `create`, the room counted after the requests
`ns` the call makes before it pushes its error (`createAfter ns`). -/
inductive Growth where
  | keep
  | grow
  | create
  | createAfter (ns : List Nat)
  deriving DecidableEq, Repr

/-- `o'` is a change of `o` that `gr` allows, the log before the call being `L0`. -/
def Growth.Ok (gr : Growth) (env : LibEnv) (L0 : List AllocEv) (o o' : TlBlocks) : Prop :=
  match gr with
  | .keep => o' = o
  | .grow => o.Le o'
  | .create => o.Le o' ∧ (env.reliable = true → FitsSeq env.A L0 o.missing → o'.hasState = true)
  | .createAfter ns => o.Le o' ∧ (env.reliable = true → FitsSeq env.A L0 (ns ++ o.missing) → o'.hasState = true)

/-- After a call from `s0` to `sf` that started with the library's blocks `o`, the caller having handed in
the blocks `lost` and received the blocks `gained`: the library's blocks are some `o'` that `gr` allows,
the trace has grown by allocator events that, replayed from `o`'s blocks and `lost`, leave exactly `o'`'s
blocks and `gained` (`LogsNet`), and the library state holds `o'` with the pool after the new log. -/
def libAfter (Rep : LibRep) (env : LibEnv) (gr : Growth) (o : TlBlocks) (lost gained : Blocks)
    (s0 sf : State) : SepProp :=
  ∃∗ o' : TlBlocks,
    ⌜gr.Ok env (allocLog s0.trace) o o' ∧ LogsNet s0 sf (o.blocks ++ lost) (o'.blocks ++ gained)⌝ ∗
      libState Rep env o' (allocLog sf.trace)

/-- The allocator has no room, after the log of `s0`, for the requests `ns` made one after another: the
condition under which a call making them may end the process for lack of memory. -/
def NoRoom (env : LibEnv) (s0 : State) (ns : List Nat) : Prop :=
  ¬ FitsSeq env.A (allocLog s0.trace) ns

/-! ## The thread-local layer (`crypto/thread_pthread.cc`, `crypto/err/err.cc`)

A concrete representation, `repC`, for the internal contracts. The error state is a 400-byte block
(`ERR_STATE`: sixteen 24-byte entries, `top`, `bottom`, `to_free`) with every entry's `data` and `to_free`
`NULL` (`ErrBytesOk`); the thread-local array is a 40-byte block of five pointers, the first
(`OPENSSL_THREAD_LOCAL_ERR`) the error state. -/

/-- An error state at `e`, a block of `A`. -/
def errState (A : Libc.AllocLog.Allocator) (e : BitVec 64) : SepProp :=
  ∃∗ bs : List (BitVec 8), ⌜∃ q : List (BitVec 32), ErrBytesOk bs q⌝ ∗ Libc.AllocLog.blockWith A e bs

/-- The thread-local layer of the calling thread with the blocks `o`, apart from `tsdView`:
`g_destructors` (slot 0 `NULL` or `err_state_free`, the latter whenever the thread has an error state),
`g_destructors_lock` (zero bytes or unlocked), and the once flag: without blocks and without the key
(`made` false), before `thread_local_init` has run (the once flag zero) or after it failed to create the
key (only when the threads interface is not reliable), each with the capacity for a key; without blocks
and with the key, the once flag done; with blocks (only with the key), the once flag done, the array, and,
with an error state, the state in the array's first slot. -/
def tlRest (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  let pl := env.pl
  (∃∗ d : BitVec 64, ⌜(d = 0#64 ∨ d = addr pl errFreeSym) ∧ (o.hasState = true → d = addr pl errFreeSym)⌝ ∗
      (pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))) ∗
  (∃∗ z : Bool, if z then pl.ρ lockSym ↦ₛ zeros 40 else env.T.mutexUnlocked (pl.ρ lockSym)) ∗
  match o with
  | .none =>
    if made then env.T.onceDone (pl.ρ onceSym)
    else
      ∃∗ fresh : Bool,
        if fresh then (pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (pl.ρ onceSym) ∗ env.T.keyFree
  | .array a =>
    ⌜made = true⌝ ∗ env.T.onceDone (pl.ρ onceSym) ∗ Libc.AllocLog.blockWith env.A a (zeros arraySize)
  | .both a e =>
    ⌜made = true⌝ ∗ env.T.onceDone (pl.ρ onceSym) ∗
      Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e

/-- The thread-local layer of the calling thread with the blocks `o`: `tlRest` and `tsdView`, for some
`made`. -/
def tlState (env : LibEnv) (o : TlBlocks) : SepProp :=
  ∃∗ made : Bool, tlRest env o made ∗ tsdView env o made

/-- The concrete representation: the thread-local layer apart from `tsdView`. -/
def repC : LibRep := tlRest

/-- Contract of `thread_local_init()`, the routine `pthread_once` runs, with a stack frame of `fr` bytes:
entered with the cells of `onceP`, it returns with `onceQ` and the trace unchanged. -/
def tliSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec Unit where
  pre _ s0 := onceP env ∗ frame s0 fr
  post _ s0 sf := ⌜sf.trace = s0.trace⌝ ∗ onceQ env ∗ frame s0 fr

/-- Contract of `CRYPTO_get_thread_local(OPENSSL_THREAD_LOCAL_ERR)` with a frame of `fr` bytes, ghost `o`:
entered with `w0 = 0` and the thread-local layer with the blocks `o`, it returns the address of the error
state (`NULL` without one) with the layer still holding `o` and the trace unchanged. -/
def getTlSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec TlBlocks where
  pre o s0 := ⌜s0.readReg32 .x0 = 0#32⌝ ∗ tlState env o ∗ frame s0 fr
  post o s0 sf := ⌜sf.readReg64 .x0 = o.errAddr ∧ sf.trace = s0.trace⌝ ∗ tlState env o ∗ frame s0 fr

/-- Contract of `CRYPTO_set_thread_local(OPENSSL_THREAD_LOCAL_ERR, value, err_state_free)` with a frame of
`fr` bytes, ghost `(o, e)`: entered with the thread-local layer with the blocks `o` (no error state),
`value = e` an error state handed in, the allocator's pool and `errno`, it returns 1 with the layer
holding an error state at `e`, or 0 with no error state, only when the threads interface is not reliable or
there is no array and no room for one;
the trace has grown by allocator events that, replayed from `o`'s blocks and `e`, leave exactly the
layer's blocks; or, when there is no array and no room for one, the process ends for lack of memory. -/
def setTlSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (TlBlocks × BitVec 64) :=
  Spec.allowOomWhen
  { pre := fun (o, e) s0 =>
      ⌜s0.readReg32 .x0 = 0#32 ∧ s0.readReg64 .x1 = e ∧ s0.readReg64 .x2 = addr env.pl errFreeSym ∧
        o.hasState = false⌝ ∗
        tlState env o ∗ errState env.A e ∗ env.A.pool (allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ frame s0 fr
    post := fun (o, e) s0 sf =>
      ∃∗ o' : TlBlocks,
        ⌜o.Le o' ∧ LogsNet s0 sf (o.blocks ++ [(e, errStateSize)]) o'.blocks ∧
          (if sf.readReg32 .x0 = 1#32 then o'.errAddr = e ∧ o'.hasState = true
           else sf.readReg32 .x0 = 0#32 ∧ o'.hasState = false ∧
             (env.reliable = false ∨ NoRoom env s0 (if o = .none then [arraySize] else [])))⌝ ∗
        tlState env o' ∗ env.A.pool (allocLog sf.trace) ∗ Libc.errnoAny env.ea ∗ frame s0 fr }
  (fun (o, _) s0 _ => NoRoom env s0 (if o = .none then [arraySize] else []))

/-- Contract of `err_state_free(state)` with a frame of `fr` bytes, ghost `e`: `state = e` holds `NULL`, or an
error state, which the call frees; the trace has grown by allocator events that, replayed from `e`'s block
(none for `NULL`), leave no block. -/
def errFreeSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (BitVec 64) where
  pre e s0 :=
    ⌜s0.readReg64 .x0 = e⌝ ∗ (if e = 0#64 then emp else errState env.A e) ∗ env.A.pool (allocLog s0.trace) ∗
      frame s0 fr
  post e s0 sf :=
    ⌜LogsNet s0 sf (if e = 0#64 then [] else [(e, errStateSize)]) []⌝ ∗ env.A.pool (allocLog sf.trace) ∗
      frame s0 fr

/-! ## Thread exit

When a thread exits, the C library calls the destructor of each thread-specific data key whose value for
the thread is not `NULL` (POSIX `pthread_key_create`), so `thread_local_destructor(pointers)` with the
library's thread-local array. -/

/-- What the C library leaves of `tsdView env o made` when it calls the key's destructor: the key's value
for the thread set to `NULL` (POSIX `pthread_key_create`); without the key, the library holds no block. -/
def tsdExit (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  ⌜made = true ∨ o = .none⌝ ∗ tsdView env .none made

/-- Contract of `thread_local_destructor(arg)` for the representation `Rep` with a frame of `fr` bytes,
ghost `(o, made)`: entered with `arg` the array's address (`NULL` without one), the library state with the
blocks `o` whose thread-specific data the C library has already reset (`tsdExit`), and the allocator's
pool, it returns with `tsdExit` unchanged, the pool, and the trace grown by allocator events that, replayed
from `o`'s blocks, leave no block; or, only when the threads interface is not reliable
(`g_destructors_lock` could not be locked), with the trace unchanged. The rest of the library state is not
given back: the thread is gone. -/
def exitSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec (TlBlocks × Bool) where
  pre := fun (o, made) s0 =>
    ⌜s0.readReg64 .x0 = o.arrayAddr⌝ ∗ Rep env o made ∗ tsdExit env o made ∗ env.A.pool (allocLog s0.trace) ∗
      frame s0 fr
  post := fun (o, made) s0 sf =>
    ⌜LogsNet s0 sf o.blocks [] ∨ (env.reliable = false ∧ sf.trace = s0.trace)⌝ ∗ tsdExit env o made ∗
      env.A.pool (allocLog sf.trace) ∗ frame s0 fr

/-! ## The error queue and the allocation wrappers (`include/openssl/err.h`, `include/openssl/mem.h`) -/

/-- Contract of `ERR_put_error(library, unused, reason, file, line)` for `Rep` with a frame of `fr` bytes,
ghost `o`: it returns with the library's blocks grown as by a lookup of the error state (`Growth.create`)
and the log accounted for (`libAfter`); or, when there is no room for creating what the error state lacks,
the process ends for lack of memory. -/
def putErrorSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec TlBlocks :=
  Spec.allowOomWhen
  { pre := fun o s0 => libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun o s0 sf => libAfter Rep env .create o [] [] s0 sf ∗ frame s0 fr }
  (fun o s0 _ => NoRoom env s0 o.missing)

/-- Contract of `ERR_get_error()` and of `ERR_clear_error()` for `Rep` with a frame of `fr` bytes, ghost
`o`: as `putErrorSpec` (each looks the error state up, creating it if missing). -/
def errQueueSpec (fr : Nat) (Rep : LibRep) (cpu : V2.Cpu) (env : LibEnv) : Spec TlBlocks :=
  putErrorSpec fr Rep cpu env

/-- A block of `OPENSSL_malloc` for `n` bytes at `p` of the allocator `A`, the `n` bytes not included: the
`malloc` block of `n + 8` bytes at `p - 8` (its token), its first 8 bytes holding `n`. -/
def opensslBlock (A : Libc.AllocLog.Allocator) (p : BitVec 64) (n : Nat) : SepProp :=
  ⌜p ≠ 8#64 ∧ (p - 8#64).toNat % Libc.mallocAlign = 0⌝ ∗
    UserSpace.within (A.live (p - 8#64) (n + 8) ∗ ((p - 8#64) ↦ₛ leN 8 n))

/-- Contract of `OPENSSL_malloc(n)` for `Rep` with a frame of `fr` bytes, ghost `o`: it returns a pointer
`p` to `n` bytes, an `OPENSSL_malloc` block, below `2^48`, handed to the caller as the block of `n + 8`
bytes at `p - 8`, the library's blocks unchanged; or `NULL`, only when `n + 8` exceeds `2^64 - 1` or the
request does not fit, with the library's blocks grown as by a lookup of the error state (an error pushed); the log accounted for
(`libAfter`); or, when `n + 8` is below `2^64` and the request does not fit, or when `n + 8` is not
(the error pushed without an allocation) and there is no room for creating what the error state lacks, the
process ends for lack of memory. -/
def opensslMallocSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec TlBlocks :=
  Spec.allowOomWhen
  { pre := fun o s0 => libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun o s0 sf =>
      let p := sf.readReg64 .x0
      let n := (s0.readReg64 .x0).toNat
      (if p = 0#64 then
        ⌜2 ^ 64 ≤ n + 8 ∨ ¬ env.A.fits (allocLog s0.trace) (n + 8)⌝ ∗ libAfter Rep env .create o [] [] s0 sf
       else
        UserSpace.within (opensslBlock env.A p n ∗ memRegion p n) ∗
          libAfter Rep env .keep o [] [(p - 8#64, n + 8)] s0 sf) ∗
        frame s0 fr }
  (fun o s0 _ =>
    let n := (s0.readReg64 .x0).toNat
    (n + 8 < 2 ^ 64 ∧ NoRoom env s0 [n + 8]) ∨ (2 ^ 64 ≤ n + 8 ∧ NoRoom env s0 o.missing))

/-- Contract of `OPENSSL_free(p)` for `Rep` with a frame of `fr` bytes, ghost `(o, p, n)`: `p` holds `NULL`, or
an `OPENSSL_malloc` block of `n` bytes, which the caller hands in (the block of `n + 8` bytes at `p - 8`)
and the call frees; the library's blocks unchanged and the log accounted for (`libAfter`). -/
def opensslFreeSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (TlBlocks × BitVec 64 × Nat) where
  pre := fun (o, p, n) s0 =>
    ⌜s0.readReg64 .x0 = p⌝ ∗ libState Rep env o (allocLog s0.trace) ∗
      (if p = 0#64 then emp else opensslBlock env.A p n ∗ memRegion p n) ∗ frame s0 fr
  post := fun (o, p, n) s0 sf =>
    libAfter Rep env .keep o (if p = 0#64 then [] else [(p - 8#64, n + 8)]) [] s0 sf ∗ frame s0 fr

/-! ## The public API (`include/openssl/aead.h`)

Contracts for `k`'s method table and a representation `Rep` of the library state. Arguments beyond the
eighth are on the stack at `sp` (`wordsAt`) and are given back unchanged. A call that may push an error
owns the library state and may grow the library's blocks (an error pushed on a thread without an error
state creates one); it may end the process for lack of memory only when there is no room for what it
allocates. -/

/-- The output region of `b` after the call, holding bytes of its length. -/
def ioAny (b : IoBuf) : SepProp :=
  ∃∗ y : List (BitVec 8), ⌜y.length = b.o.length⌝ ∗ b.post y

/-- The iovecs `vs` after the call, each output holding bytes of its length. -/
def iovecsAny (vs : List IoBuf) : SepProp :=
  sepAll (vs.map ioAny)

/-- Contract of `EVP_aead_chacha20_poly1305()` / `EVP_aead_xchacha20_poly1305()`: returns `k`'s table, the
trace unchanged. -/
def getAeadSpec (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec Unit where
  pre _ _ := emp
  post _ s0 sf := ⌜sf.readReg64 .x0 = k.table env.pl ∧ sf.trace = s0.trace⌝

/-- Contract of `EVP_AEAD_key_length`, `_nonce_length`, `_max_overhead`, `_max_tag_len` on `k`'s table:
the trace unchanged. -/
def aeadQuerySpec (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec Unit where
  pre _ s0 := ⌜s0.readReg64 .x0 = k.table env.pl⌝
  post _ s0 sf := ⌜sf.trace = s0.trace⌝

/-- Contract of `EVP_AEAD_CTX_zero(ctx)` with a frame of `fr` bytes: the 576 bytes at `ctx` zero, the trace
unchanged. -/
def ctxZeroSpec (fr : Nat) (_cpu : V2.Cpu) (_env : LibEnv) : Spec Unit where
  pre _ s0 := memRegion (s0.readReg64 .x0) ctxSize ∗ frame s0 fr
  post _ s0 sf := ⌜sf.trace = s0.trace⌝ ∗ (s0.readReg64 .x0 ↦ₛ zeros ctxSize) ∗ frame s0 fr

/-- Contract of `EVP_AEAD_CTX_init(ctx, aead, key, key_len, tag_len, impl)` and
`EVP_AEAD_CTX_init_with_direction(ctx, aead, key, key_len, tag_len, dir)` for `k`'s table, `Rep`, a frame of
`fr` bytes, ghost `(o, c, kb, roK)`: entered with 576 bytes `c` at `ctx`, `aead` `k`'s table, the `key_len`
bytes `kb` at `key`, it returns 1 with a context initialised for `k` with `kb` and the tag length `tag_len`
(16 for 0) when `key_len = 32` and `tag_len ≤ 16`, the library's blocks unchanged, otherwise 0 with the
context's `aead` pointer `NULL`, the library's blocks grown as by a lookup of the error state (an error
pushed); the log accounted for (`libAfter`); or, when the arguments are refused and there
is no room for creating what the error state lacks, the process ends for lack of memory. -/
def ctxInitSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (TlBlocks × List (BitVec 8) × List (BitVec 8) × Bool) :=
  Spec.allowOomWhen
  { pre := fun (o, c, kb, roK) s0 =>
      ⌜c.length = ctxSize ∧ s0.readReg64 .x1 = k.table env.pl ∧ (s0.readReg64 .x3).toNat = kb.length⌝ ∗
        (s0.readReg64 .x0 ↦ₛ c) ∗ bytesIn roK (s0.readReg64 .x2) kb ∗ libState Rep env o (allocLog s0.trace) ∗
        frame s0 fr
    post := fun (o, _, kb, roK) s0 sf =>
      let tl := (s0.readReg64 .x4).toNat
      bytesIn roK (s0.readReg64 .x2) kb ∗ frame s0 fr ∗
      libAfter Rep env (if initErr kb.length tl = none then .keep else .create) o [] [] s0 sf ∗
      ∃∗ c' : List (BitVec 8),
        ⌜if initErr kb.length tl = none then sf.readReg32 .x0 = 1#32 ∧ CtxOk env.pl k kb (effTagLen tl) c'
         else sf.readReg32 .x0 = 0#32 ∧ AeadPtrOk env.pl c' ∧ c'.take 8 = zeros 8⌝ ∗
        (s0.readReg64 .x0 ↦ₛ c') }
  (fun (o, _, kb, _) s0 _ => initErr kb.length (s0.readReg64 .x4).toNat ≠ none ∧ NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_cleanup(ctx)` with a frame of `fr` bytes, ghost `c`: entered with the context
bytes `c`, whose `aead` pointer is `NULL` or one of the two tables, it returns with the `aead` pointer
`NULL` and the trace unchanged. -/
def ctxCleanupSpec (fr : Nat) (_cpu : V2.Cpu) (env : LibEnv) : Spec (List (BitVec 8)) where
  pre c s0 := ⌜AeadPtrOk env.pl c⌝ ∗ (s0.readReg64 .x0 ↦ₛ c) ∗ frame s0 fr
  post _ s0 sf :=
    ⌜sf.trace = s0.trace⌝ ∗
      (∃∗ c' : List (BitVec 8), ⌜AeadPtrOk env.pl c' ∧ c'.take 8 = zeros 8⌝ ∗ (s0.readReg64 .x0 ↦ₛ c')) ∗
      frame s0 fr

/-- Contract of `EVP_AEAD_CTX_new(aead, key, key_len, tag_len)` for `k`'s table, `Rep`, a frame of `fr`
bytes, ghost `(o, kb, roK)`: it returns a context `p` initialised for `k` with `kb` and the tag length
`tag_len` (16 for 0), an `OPENSSL_malloc` block of 576 bytes below `2^48`, handed to the caller as the
block of 584 bytes at `p - 8`, the library's blocks unchanged; or `NULL`, with the library's blocks grown
as by a lookup of the error state (an error pushed), the room counted after the 584-byte request when the
arguments are refused (`Growth.createAfter`);
`p` is not `NULL` only when `key_len = 32` and `tag_len ≤ 16`, and then it is not `NULL` when a request
for 584 bytes fits; the log accounted for (`libAfter`); or, when a request for 584 bytes does not fit, or
when the arguments are refused and there is no room for the context followed by creating what the error
state lacks, the process ends for lack of memory. -/
def ctxNewSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (TlBlocks × List (BitVec 8) × Bool) :=
  Spec.allowOomWhen
  { pre := fun (o, kb, roK) s0 =>
      ⌜s0.readReg64 .x0 = k.table env.pl ∧ (s0.readReg64 .x2).toNat = kb.length⌝ ∗
        bytesIn roK (s0.readReg64 .x1) kb ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (o, kb, roK) s0 sf =>
      let p := sf.readReg64 .x0
      let tl := (s0.readReg64 .x3).toNat
      let ok := initErr kb.length tl = none
      ⌜(p ≠ 0#64 → ok) ∧ (ok → env.A.fits (allocLog s0.trace) (ctxSize + 8) → p ≠ 0#64)⌝ ∗
      bytesIn roK (s0.readReg64 .x1) kb ∗ frame s0 fr ∗
      if p = 0#64 then libAfter Rep env (.createAfter (if ok then [] else [ctxSize + 8])) o [] [] s0 sf
      else
        UserSpace.within (opensslBlock env.A p ctxSize ∗
          ∃∗ c : List (BitVec 8), ⌜CtxOk env.pl k kb (effTagLen tl) c⌝ ∗ (p ↦ₛ c)) ∗
        libAfter Rep env .keep o [] [(p - 8#64, ctxSize + 8)] s0 sf }
  (fun (o, kb, _) s0 _ => NoRoom env s0 [ctxSize + 8] ∨
    (initErr kb.length (s0.readReg64 .x3).toNat ≠ none ∧ NoRoom env s0 ((ctxSize + 8) :: o.missing)))

/-- Contract of `EVP_AEAD_CTX_free(ctx)` for `Rep` with a frame of `fr` bytes, ghost `(o, p)`: either
`ctx = p = NULL`, or a context from `EVP_AEAD_CTX_new` (an `OPENSSL_malloc` block of 576 bytes whose `aead`
pointer is `NULL` or one of the two tables), which the caller hands in (the block of 584 bytes at
`p - 8`) and the call frees; the library's blocks unchanged and the log accounted for (`libAfter`). -/
def ctxFreeSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec (TlBlocks × BitVec 64) where
  pre := fun (o, p) s0 =>
    ⌜s0.readReg64 .x0 = p⌝ ∗ libState Rep env o (allocLog s0.trace) ∗
      (if p = 0#64 then emp
       else opensslBlock env.A p ctxSize ∗ ∃∗ c : List (BitVec 8), ⌜AeadPtrOk env.pl c⌝ ∗ (p ↦ₛ c)) ∗
      frame s0 fr
  post := fun (o, p) s0 sf =>
    libAfter Rep env .keep o (if p = 0#64 then [] else [(p - 8#64, ctxSize + 8)]) [] s0 sf ∗ frame s0 fr

/-- Contract of `EVP_AEAD_CTX_aead(ctx)`, ghost `(c, ro)`: reads the 576 context bytes `c`, the trace
unchanged. -/
def ctxAeadSpec (_cpu : V2.Cpu) (_env : LibEnv) : Spec (List (BitVec 8) × Bool) where
  pre g s0 := ⌜g.1.length = ctxSize⌝ ∗ bytesIn g.2 (s0.readReg64 .x0) g.1
  post g s0 sf := ⌜sf.trace = s0.trace⌝ ∗ bytesIn g.2 (s0.readReg64 .x0) g.1

/-- Contract of `EVP_AEAD_CTX_get_iv(ctx, out_iv, out_len)` for `k`, `Rep`, a frame of `fr` bytes, ghost
`(x, o)`: on a context initialised for `k` it returns with the context unchanged, the library's blocks
grown as by a lookup of the error state (it pushes an error), the log accounted for (`libAfter`); or, when
there is no room for creating what the error state lacks, the process ends for lack of memory. -/
def ctxGetIvSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (x, o) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c⌝ ∗ bytesIn x.ro (s0.readReg64 .x0) x.c ∗
        libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (x, o) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗ libAfter Rep env .create o [] [] s0 sf ∗ frame s0 fr }
  (fun (_, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_tag_len(ctx, out_tag_len, in_len, extra_in_len)` for `k`, `Rep`, a frame of
`fr` bytes, ghost `(x, o)`: on a context initialised for `k` it returns with 8 bytes written at
`out_tag_len`, the context unchanged, the library's blocks grown, the log accounted for (`libAfter`); or,
when there is no room for creating what the error state lacks, the process ends for lack of memory. -/
def ctxTagLenSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (x, o) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c⌝ ∗ bytesIn x.ro (s0.readReg64 .x0) x.c ∗
        memRegion (s0.readReg64 .x1) 8 ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (x, o) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗ memRegion (s0.readReg64 .x1) 8 ∗
        libAfter Rep env .grow o [] [] s0 sf ∗ frame s0 fr }
  (fun (_, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_seal(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad,
ad_len)` (`ad`, `ad_len` on the stack) for `k`, `Rep`, a frame of `fr` bytes, ghost `(g, o)`: entered with a
context initialised for `k`, the input and output region (in place, separate, or overlapping), the nonce and
the AD (each on its own, or inside the output region), it returns with the output region and the 8 bytes at
`out_len` written, everything else given back unchanged, the library's blocks grown and the log accounted
for (`libAfter`); or, when there is no room for creating what the error state lacks, the process ends for
lack of memory. -/
def ctxSealSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (OneG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (g, o) s0 =>
      let n := g.io.x.length
      let m := (s0.readReg64 .x3).toNat
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x6 ∧
        g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x7).toNat = n ∧ g.io.chk = n ∧
        g.io.o.length = outRegionLen g.io n m ∧ (s0.readReg64 .x5).toNat = g.nonce.length ∧
        g.lenCell.length = 8⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (g, o) s0 sf =>
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      ioAny g.io ∗ memRegion (s0.readReg64 .x2) 8 ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_open(ctx, out, out_len, max_out_len, nonce, nonce_len, in, in_len, ad,
ad_len)` for `k`, `Rep`, a frame of `fr` bytes, ghost `(g, o)`: as `ctxSealSpec`, the input a ciphertext
followed by a tag of the context's tag length. -/
def ctxOpenSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (OneG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (g, o) s0 =>
      let n := g.io.x.length
      let m := (s0.readReg64 .x3).toNat
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x6 ∧
        g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x7).toNat = n ∧ g.io.chk = n - g.ctx.tl ∧
        g.io.o.length = outRegionLen g.io n m ∧ (s0.readReg64 .x5).toNat = g.nonce.length ∧
        g.lenCell.length = 8⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (g, o) s0 sf =>
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      ioAny g.io ∗ memRegion (s0.readReg64 .x2) 8 ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, o) s0 _ => NoRoom env s0 o.missing)

/-- Where `EVP_AEAD_CTX_seal_scatter` admits the nonce, the extra input and the AD inside written memory:
`out`. -/
def scatterRegions (g : OneG) : List (BitVec 64 × Nat) := g.outRegion

/-- Contract of `EVP_AEAD_CTX_seal_scatter(ctx, out, out_tag, out_tag_len, max_out_tag_len, nonce,
nonce_len, in, in_len, extra_in, extra_in_len, ad, ad_len)` (the last five on the stack) for `k`, `Rep`, a
frame of `fr` bytes, ghost `(g, o)` (`xs` the extra input, `tagBuf` the `max_out_tag_len` bytes at
`out_tag`; the extra input, the nonce and the AD each on its own or inside `out`): it returns with `out`,
`out_tag` and the 8 bytes at `out_tag_len` written, everything else given back unchanged, the library's
blocks grown and the log accounted for (`libAfter`); or, when there is no room for creating what the error
state lacks, the process ends for lack of memory. -/
def ctxSealScatterSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (OneG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (g, o) s0 =>
      let n := g.io.x.length
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x7 ∧
        g.io.out = s0.readReg64 .x1 ∧ g.io.chk = n ∧ g.io.o.length = n ∧
        (s0.readReg64 .x4).toNat = g.tagBuf.length ∧ (s0.readReg64 .x6).toNat = g.nonce.length ∧
        g.lenCell.length = 8⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
      (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      wordsAt s0.sp [BitVec.ofNat 64 n, g.xAddr, BitVec.ofNat 64 g.xs.length, g.adAddr,
        BitVec.ofNat 64 g.ad.length] ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗ argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗
      libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (g, o) s0 sf =>
      let n := g.io.x.length
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗
      wordsAt s0.sp [BitVec.ofNat 64 n, g.xAddr, BitVec.ofNat 64 g.xs.length, g.adAddr,
        BitVec.ofNat 64 g.ad.length] ∗
      argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗
      ioAny g.io ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗ memRegion (s0.readReg64 .x3) 8 ∗
      libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_open_gather(ctx, out, nonce, nonce_len, in, in_len, in_tag, in_tag_len, ad,
ad_len)` (`ad`, `ad_len` on the stack) for `k`, `Rep`, a frame of `fr` bytes, ghost `(g, o)` (`xs` the tag at
`in_tag`, the nonce and the AD, each on its own or inside `out`): it returns with `out` written,
everything else given back unchanged, the library's blocks grown and the log accounted for (`libAfter`);
or, when there is no room for creating what the error state lacks, the process ends for lack of memory. -/
def ctxOpenGatherSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (OneG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (g, o) s0 =>
      let n := g.io.x.length
      ⌜CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x4 ∧
        g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x5).toNat = n ∧ g.io.chk = n ∧ g.io.o.length = n ∧
        (s0.readReg64 .x3).toNat = g.nonce.length ∧ s0.readReg64 .x6 = g.xAddr ∧
        (s0.readReg64 .x7).toNat = g.xs.length⌝ ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ g.io.pre ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗
      argPre g.xAt s0 g.outRegion g.xAddr g.xs ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (g, o) s0 sf =>
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      argPost g.xAt g.xAddr g.xs ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPost g.adAt g.adAddr g.ad ∗ frame s0 fr ∗ ioAny g.io ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_sealv(ctx, iovec, num_iovec, out_tag, out_tag_len, max_out_tag_len, nonce,
nonce_len, aadvec, num_aadvec)` (the last two on the stack) for `k`, `Rep`, a frame of `fr` bytes, ghost
`(x, g, o)` (the nonce and the AAD on their own): it returns with every output, `out_tag` and the 8 bytes at
`out_tag_len` written, everything else given back unchanged, the library's blocks grown and the log
accounted for (`libAfter`); or, when there is no room for creating what the error state lacks, the process
ends for lack of memory. -/
def ctxSealvSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × VecG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (x, g, o) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.tagBuf.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.nonce.length⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      iovecsPre g.vs ∗ aadPre s0 [] g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x4 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 [] (s0.readReg64 .x6) g.nonce ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (x, g, o) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 fr ∗
      iovecsAny g.vs ∗ memRegion (s0.readReg64 .x3) g.tagBuf.length ∗ memRegion (s0.readReg64 .x4) 8 ∗
      libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, _, o) s0 _ => NoRoom env s0 o.missing)

/-- Contract of `EVP_AEAD_CTX_openv_detached(ctx, iovec, num_iovec, nonce, nonce_len, in_tag, in_tag_len,
aadvec, num_aadvec)` (`num_aadvec` on the stack) for `k`, `Rep`, a frame of `fr` bytes, ghost `(x, g, o)`
(`tagBuf` the tag at `in_tag`; the nonce and the AAD on their own): it returns with every output written,
everything else given back unchanged, the library's blocks grown and the log accounted for (`libAfter`);
or, when there is no room for creating what the error state lacks, the process ends for lack of memory. -/
def ctxOpenvDetachedSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × VecG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (x, g, o) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x4).toNat = g.nonce.length ∧ (s0.readReg64 .x6).toNat = g.tagBuf.length⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      wordsAt s0.sp [BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x7) g.vs g.as ∗
      iovecsPre g.vs ∗ aadPre s0 [] g.as ∗ argPre g.nonceAt s0 [] (s0.readReg64 .x3) g.nonce ∗
      bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (x, g, o) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗ wordsAt s0.sp [BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x7) g.vs g.as ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗ bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
      frame s0 fr ∗ iovecsAny g.vs ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, _, o) s0 _ => NoRoom env s0 o.missing)

/-- `EVP_AEAD_CTX_openv` copies the iovec array to the heap (`OPENSSL_malloc` of 24 bytes per iovec): the
input and AAD lengths each add up to less than `2^64`, more than 16 iovecs, none overlapping its output. -/
abbrev OpenvAllocates (g : VecG) : Prop :=
  g.Sized ∧ 16 < g.vs.length ∧ ¬ g.vs.any (·.mode = .overlap)

/-- The requests of `EVP_AEAD_CTX_openv` for `g`: the copy of the iovec array (24 bytes per iovec and the
8-byte size prefix) when it is made. -/
def openvCopy (g : VecG) : List Nat :=
  if OpenvAllocates g then [24 * g.vs.length + 8] else []

/-- Contract of `EVP_AEAD_CTX_openv(ctx, iovec, num_iovec, out_total_bytes, nonce, nonce_len, aadvec,
num_aadvec)` for `k`, `Rep`, a frame of `fr` bytes, ghost `(x, g, o)` (the nonce and the AAD on their own):
it returns with every output and the 8 bytes at `out_total_bytes` written, everything else given back
unchanged, the library's blocks grown and the log accounted for (`libAfter`: the copy of the iovec array,
when it is made, is freed within the call); or, when there is no room for the copy followed by creating
what the error state lacks, or for the latter alone, the process ends for lack of memory. -/
def ctxOpenvSpec (fr : Nat) (Rep : LibRep) (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec (CtxG × VecG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (x, g, o) s0 =>
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.nonce.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.as.length⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x6) g.vs g.as ∗
      iovecsPre g.vs ∗ aadPre s0 [] g.as ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 [] (s0.readReg64 .x4) g.nonce ∗ libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun (x, g, o) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x6) g.vs g.as ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ frame s0 fr ∗
      iovecsAny g.vs ∗ memRegion (s0.readReg64 .x3) 8 ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun (_, g, o) s0 _ => NoRoom env s0 (openvCopy g ++ o.missing) ∨ NoRoom env s0 o.missing)

/-! ## The goal -/

/-- The stack frames of the contracts, by the function's C name: those of
`ChachaPolyBoringsslV2.fr`, and for `thread_local_destructor` and `err_state_free` the deepest stack
each uses below its entry `sp` (a hook's 4096 bytes included). -/
def fr : String → Nat
  | "thread_local_destructor" => 4192
  | "err_state_free" => 4128
  | s => ChachaPolyBoringsslV2.fr s

/-- The public functions of `k` (its own `EVP_aead_*` getter, and the `EVP_AEAD_*` functions on its table
and contexts) meet their contracts for `Rep`: the seal and open family with the addresses its
preconditions own or read below `2^48`, the others at any address. -/
def ApiOk (k : Kind) (Rep : LibRep) : Prop :=
  publicOkAll (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
    (getAeadSpec k) ∧
  publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k) ∧
  publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k) ∧
  publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k) ∧
  publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k) ∧
  publicOkAll "EVP_AEAD_CTX_zero" (ctxZeroSpec (fr "EVP_AEAD_CTX_zero")) ∧
  publicOkAll "EVP_AEAD_CTX_new" (ctxNewSpec (fr "EVP_AEAD_CTX_new") Rep k) ∧
  publicOkAll "EVP_AEAD_CTX_free" (ctxFreeSpec (fr "EVP_AEAD_CTX_free") Rep) ∧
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
  publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") Rep k)

/-- The functions shared by both AEADs meet their contracts for `Rep`, at any address: `ERR_get_error`,
`ERR_clear_error` (exports), `ERR_put_error`, `OPENSSL_malloc`, `OPENSSL_free` (declared in the installed
headers `err.h` and `mem.h`, symbols of the block), and the thread-exit destructor `thread_local_destructor`.
-/
def CommonOk (Rep : LibRep) : Prop :=
  publicOkAll "ERR_get_error" (errQueueSpec (fr "ERR_get_error") Rep) ∧
  publicOkAll "ERR_clear_error" (errQueueSpec (fr "ERR_clear_error") Rep) ∧
  internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") Rep) ∧
  internalOkAll "OPENSSL_malloc" (opensslMallocSpec (fr "OPENSSL_malloc") Rep) ∧
  internalOkAll "OPENSSL_free" (opensslFreeSpec (fr "OPENSSL_free") Rep) ∧
  internalOkAll tldSym (exitSpec (fr "thread_local_destructor") Rep)

/-- `Rep` holds, with no blocks and the key not created, next to `tsdView`, of the load image of the
writable data objects together with the C library's capacity for one more thread-specific data key, for
every environment. -/
def InitOk (Rep : LibRep) : Prop :=
  ∀ env : LibEnv, bssInit env.pl ∗ env.T.keyFree ⊢ Rep env .none false ∗ tsdView env .none false

/-- The total size of the `malloc` events of `L`. -/
def mallocTotal (L : List AllocEv) : Nat :=
  (L.map fun e => match e with | .malloc _ n => n | .free _ _ => 0).sum

/-- The C library of `env` and `externs` is a working one: after any log of at most 1,024 events, a
request fits when it and the log's allocations total at most 65,536 bytes; `malloc` can return a block of
584 bytes on an empty log; `pthread_key_create` can create a key, `pthread_setspecific` can set a value
(`NULL` to a nonzero one) and `pthread_mutex_lock` can lock a mutex. -/
def LibcWorks (env : LibEnv) (externs : String → Option (State → State)) : Prop :=
  (∀ (L : List AllocEv) (n : Nat), L.length ≤ 1024 → mallocTotal L + n ≤ 65536 → env.A.fits L n) ∧
  (∃ e, HookCanSucceed env.pl externs "malloc" (Libc.AllocLog.mallocSpec env.A env.ea) (ctxSize + 8, e, [])
    (fun sf => sf.readReg64 .x0 ≠ 0#64)) ∧
  (∃ g, HookCanSucceed env.pl externs "pthread_key_create" (Libc.keyCreateFreeSpec env.T).keepsTrace g
    (fun sf => sf.readReg32 .x0 = 0#32)) ∧
  (∃ k d v', v' ≠ 0#64 ∧ HookCanSucceed env.pl externs "pthread_setspecific"
    (Libc.setSpecificSpec env.T.toPthread).keepsTrace (k, d, 0#64, v') (fun sf => sf.readReg32 .x0 = 0#32)) ∧
  (∃ m, HookCanSucceed env.pl externs "pthread_mutex_lock" (Libc.mutexLockSpec env.T.toPthread).keepsTrace m
    (fun sf => sf.readReg32 .x0 = 0#32))

/-- The contracts' hypotheses can hold together, for a working C library with a reliable threads
interface: some CPU, environment with `reliable` set, and hooks satisfy `EnvOk` and `LibcWorks`. -/
def NonVacuous : Prop :=
  ∃ (cpu : V2.Cpu) (env : LibEnv) (externs : String → Option (State → State)),
    env.reliable = true ∧ EnvOk cpu env externs ∧ LibcWorks env externs

/-- The goal: the hypotheses are satisfiable, and one representation of the library state, holding no
blocks in the load image, is kept by every function a user can call, of both AEADs, and is consumed by the
thread-exit destructor, which meet their contracts. -/
def GoalOk : Prop :=
  NonVacuous ∧ ∃ Rep : LibRep, InitOk Rep ∧ CommonOk Rep ∧ ApiOk .chacha Rep ∧ ApiOk .xchacha Rep

/-! ## Calls in sequence -/

/-- One call's stretch of the log: the library's blocks before (`o`) and after (`o'`), the blocks the
caller handed in (`lost`) and received (`gained`), and the allocator events. -/
structure Call where
  o : TlBlocks
  lost : Blocks
  evs : List AllocEv
  o' : TlBlocks
  gained : Blocks

/-- The call's events meet the log clause of its contract: replayed from the library's blocks before and
the blocks handed in, they leave the library's blocks after and the blocks handed back (`NetLog`). -/
def Call.Ok (c : Call) : Prop :=
  NetLog (c.o.blocks ++ c.lost) c.evs (c.o'.blocks ++ c.gained)

/-- A thread's calls `cs`, in order, from the library's blocks `o`, the caller holding the blocks `C`, end
with the caller holding the blocks `C'` and the library none: each call starts from the library's blocks
the previous one left, meets its log clause, hands in blocks the caller holds, and allocates no block at an
address the caller still holds; after the last call the library holds no block (the thread has exited).
-/
def RunOk : TlBlocks → Blocks → List Call → Blocks → Prop
  | o, C, [], C' => o = .none ∧ C' = C
  | o, C, c :: cs, C' =>
    c.o = o ∧ c.Ok ∧
      ∃ rest : Blocks, (c.lost ++ rest).Perm C ∧
        (∀ (p : BitVec 64) (n : Nat), AllocEv.malloc p n ∈ c.evs → rest.sizeAt p = none) ∧
        RunOk c.o' (rest ++ c.gained) cs C'

/-! ## Calls in sequence, on the trace -/

/-- One call from the state `s0` to the state `sf`: the library's blocks before (`o`) and after (`o'`), the
blocks the caller handed in (`lost`) and received (`gained`). -/
structure Step where
  s0 : State
  sf : State
  o : TlBlocks
  lost : Blocks
  o' : TlBlocks
  gained : Blocks

/-- The call meets the log clause every contract of the mission gives (`LogsNet`): the trace grew by allocator
events only, each allocation fresh in the whole log, and these, replayed from the library's blocks before and
the blocks handed in, leave the library's blocks after and the blocks handed back. -/
def Step.Ok (c : Step) : Prop :=
  LogsNet c.s0 c.sf (c.o.blocks ++ c.lost) (c.o'.blocks ++ c.gained)

/-- A thread's calls `cs`, in order, from the library's blocks `o`, the caller holding the blocks `C` and the
allocation log `L`, end with the library holding the blocks `of`, the caller holding the blocks `C'` and the
allocation log `Lf`: each call starts from the library's blocks the previous one left and from the allocation
log the previous one left (between calls no allocator event is recorded), meets its log clause (`Step.Ok`) and
hands in blocks the caller holds. -/
def StepsOk : TlBlocks → Blocks → List AllocEv → List Step → TlBlocks → Blocks → List AllocEv → Prop
  | o, C, L, [], of, C', Lf => of = o ∧ C' = C ∧ Lf = L
  | o, C, L, c :: cs, of, C', Lf =>
    c.o = o ∧ allocLog c.s0.trace = L ∧ c.Ok ∧
      ∃ rest : Blocks, (c.lost ++ rest).Perm C ∧
        StepsOk c.o' (rest ++ c.gained) (allocLog c.sf.trace) cs of C' Lf

end AeadNoLeaksBoringssl



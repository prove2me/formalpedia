-- Prove2me | Definitions.hex_d4.hex_e0.Def_Libc_Pthread
-- name    : Libc_Pthread
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T00:49:02.834737+00:00
-- url     : https://prove2.me/theorems/d4e0b443-1309-5acb-9d82-d4b1d3188c0b
-- title:
--   Contracts of pthread_once, thread-specific data and mutexes, for one calling thread
-- statement:
--   Hook contracts (`cExtern`, as in bundle `Libc_Malloc`) for the POSIX.1-2024 functions `pthread_once`, `pthread_key_create`, `pthread_getspecific`, `pthread_setspecific`, `pthread_mutex_lock` and `pthread_mutex_unlock`, for a single calling thread. The C library's private state is abstract: a `Pthread` interface `T` names what the library keeps for a `pthread_once_t` whose routine has run (`T.onceDone`), for a key with its destructor and the calling thread's value (`T.tsd k d v`), and for a mutex (`T.mutex`, over `T.mutexBytes` bytes), and the contracts hold for every interface. Two facts are not abstract, because programs rely on them in static data: `PTHREAD_ONCE_INIT` is the `int` 0, and `PTHREAD_MUTEX_INITIALIZER` is all zero bytes, which an interface must accept as an unlocked mutex (`mutex_init`).
--   - `onceSpec T P Q`: the first call with `o` holding `PTHREAD_ONCE_INIT` runs the routine, taking `P` to `Q`, and returns 0 with `o` done; a later call returns 0 and changes nothing. The contract is parameterized by what the routine does (memory only, as it takes no argument and returns nothing): a hook cannot run program code, so a caller assumes it for its own routine and proves separately that the routine has that effect. A call from inside the routine on the same `o` is not covered.
--   - `keyCreateSpec T`: `pthread_key_create(kp, d)` stores a new key `k` at `kp` (4 bytes) with destructor `d` and the value `NULL` for the calling thread and returns 0, or returns a nonzero error number (POSIX lists `EAGAIN` and `ENOMEM`) with the 4 bytes at `kp` unspecified. Destructors run when a thread exits, which no contract here describes.
--   - `getSpecificSpec T`: `pthread_getspecific(k)` returns the calling thread's value for `k`. `setSpecificSpec T`: `pthread_setspecific(k, v)` sets it and returns 0, or returns a nonzero error number (POSIX lists `ENOMEM`) and leaves the old value.
--   - `mutexLockSpec T`: `pthread_mutex_lock(m)` on a mutex the calling thread does not hold locks it and returns 0, or returns a nonzero error number and leaves it unlocked; `mutexUnlockSpec T`: `pthread_mutex_unlock(m)` on a held mutex unlocks it and returns 0.
--   - `keyCreateNoFailSpec T`, `setSpecificNoFailSpec T`, `mutexLockNoFailSpec T`: the contracts of a reliable threads implementation, `keyCreateSpec`, `setSpecificSpec` and `mutexLockSpec` with, in addition, the return value 0. No C library promises this; a hook meeting it is the hypothesis under which a caller's failure branches for these calls are unreachable.
--
--   POSIX.1-2024's defining sentences: `pthread_once`, “The first call to pthread_once() by any thread in a process, with a given once_control, shall call the init_routine with no arguments. Subsequent calls of pthread_once() with the same once_control shall not call the init_routine. On return from pthread_once(), init_routine shall have completed. The once_control parameter shall determine whether the associated initialization routine has been called.”; `pthread_key_create`, “The pthread_key_create() function shall create a thread-specific data key visible to all threads in the process.”, “Upon key creation, the value NULL shall be associated with the new key in all active threads.”; `pthread_getspecific`, “The pthread_getspecific() function shall return the value currently bound to the specified key on behalf of the calling thread.”; `pthread_setspecific`, “The pthread_setspecific() function shall associate a thread-specific value with a key obtained via a previous call to pthread_key_create().”; `pthread_mutex_lock`, “The mutex object referenced by mutex shall be locked by a call to pthread_mutex_lock() that returns zero or [EOWNERDEAD]. If the mutex is already locked by another thread, the calling thread shall block until the mutex becomes available. This operation shall return with the mutex object referenced by mutex in the locked state with the calling thread as its owner.”; `pthread_mutex_unlock`, “The pthread_mutex_unlock() function shall release the mutex object referenced by mutex.” The contracts are stricter than POSIX in three places, each true of musl 1.2.5 and glibc 2.41. `pthread_once` and `pthread_mutex_unlock` (of a default mutex the caller holds) return 0, where POSIX allows an error number: “If successful, the pthread_mutex_lock(), pthread_mutex_trylock(), and pthread_mutex_unlock() functions shall return zero; otherwise, an error number shall be returned to indicate the error.” A failed `pthread_setspecific` leaves the old value, which POSIX does not promise: its page says nothing about the value after a failure, and XSH 2.3 says “If an error condition is detected, the action requested may have been partially performed, unless otherwise stated.” Every caller needs that clause: after a failure it must either keep the value it passed alive forever or free it, trusting that the key does not hold it (BoringSSL's `CRYPTO_set_thread_local` frees). glibc's `pthread_setspecific` fails before storing, and musl's never fails.
--
--   `T.mutexBytes` is 40 in musl and 48 in glibc on AArch64; the interface leaves it free and a caller fixes it. The concrete claims were checked against musl 1.2.5 and glibc 2.41 (repository `dbenbenn/arm64-semantics-p2m`, `LibcTests/pthread_malloc`).
--
--   **Caution (2026-12-04).** `keyCreateNoFailSpec` cannot hold together with `setSpecificNoFailSpec` and `getSpecificSpec`: its precondition is the 4 bytes at `kp` alone, so under a frame owning all other memory a successful call can only produce a `T.tsd k d NULL` that holds of empty memory, and then no interface meets the three contracts together (`ChachaPolyBoringssl.nonVacuous`, Disproved by submission c3b1541e). A caller that needs a reliable `pthread_key_create` should use bundle `Libc_PthreadKeys`, whose `keyCreateFreeNoFailSpec` also takes the resource `T.keyFree`. The other contracts here are unaffected and `Libc_PthreadKeys` uses them.
-- source:
--   IEEE Std 1003.1-2024 (POSIX.1-2024), The Open Group Base Specifications Issue 8 (https://pubs.opengroup.org/onlinepubs/9799919799/), pthread_once, pthread_key_create, pthread_getspecific, pthread_setspecific, pthread_mutex_lock, pthread_mutex_unlock, as hook contracts for one calling thread

import Definitions.hex_51.hex_35.Def_Musl_ExternHooks

/-!
# Contracts of `pthread_once`, thread-specific data and mutexes

Contracts, in the form of DeepMind's external C hook contracts (`cExtern`), for the POSIX.1-2024
functions `pthread_once`, `pthread_key_create`, `pthread_getspecific`, `pthread_setspecific`,
`pthread_mutex_lock` and `pthread_mutex_unlock`, for a single calling thread: arguments in `x0`,
`x1`, the result in `x0`, and `externStack` bytes of stack below the caller's stack pointer.

The C library's private state is abstract, as the allocator's is (`Arm64.Allocator`): a `Pthread`
interface names what the library keeps for a `pthread_once_t` whose routine has run, for a
thread-specific data key, and for a mutex, and the contracts hold for every interface. Two facts are
not abstract, because programs rely on them in static data: `PTHREAD_ONCE_INIT` is the `int` 0, and
`PTHREAD_MUTEX_INITIALIZER` is all zero bytes (`mutexBytes` of them: 40 in musl, 48 in glibc, on
AArch64). An interface must show that zero bytes are an unlocked mutex (`mutex_init`).

- `pthread_once(o, init)`: the first call with `o` holding `PTHREAD_ONCE_INIT` calls `init()` and
  returns 0 with `o` done; a later call returns 0 and does nothing. The contract is parameterized by
  what `init` does, `P` before and `Q` after (memory only, as `init` takes no argument and returns
  nothing), so it is met by a C library together with an `init` that meets that: a hook cannot run
  program code, and the caller proves its routine separately. A call made from inside `init` on the
  same `o` (which would wait for itself forever) is not covered: the precondition is `o` initial or
  done.
- `pthread_key_create(kp, d)` stores a new key `k` in the `pthread_key_t` (4 bytes) at `kp`, with
  destructor `d` and the value `NULL` for the calling thread, and returns 0; or returns an error
  number (POSIX lists `EAGAIN`, no key left, and `ENOMEM`; any nonzero value is admitted, so a caller
  that tests for one code only is not covered), with the 4 bytes at `kp` unspecified. Destructors run
  when a thread exits, which no contract here describes.
- `pthread_getspecific(k)` returns the calling thread's value for the key `k`.
- `pthread_setspecific(k, v)` sets it to `v` and returns 0, or returns an error number (POSIX lists
  `ENOMEM`; any nonzero value is admitted) and leaves the old value. POSIX does not promise the
  last part: its page says nothing about the value after a failure, and XSH 2.3 allows "the action
  requested may have been partially performed, unless otherwise stated". The contract states it
  because no caller can do without it: after a failure a caller must either keep `v` alive forever
  (a leak) or free it and trust that the key does not hold it (BoringSSL's `CRYPTO_set_thread_local`
  frees). glibc 2.41 and musl 1.2.5 fail before storing.
- `pthread_mutex_lock(m)` on a mutex the calling thread has not locked locks it and returns 0, or
  returns an error number and leaves it unlocked (POSIX lists `EAGAIN`, `EINVAL`, `EOWNERDEAD`,
  `ENOTRECOVERABLE` for some mutex types; any nonzero value is admitted). `pthread_mutex_unlock(m)`
  on a mutex the calling thread holds unlocks it and returns 0.
- A reliable threads implementation (`keyCreateNoFailSpec`, `setSpecificNoFailSpec`,
  `mutexLockNoFailSpec`): one whose `pthread_key_create`, `pthread_setspecific` and
  `pthread_mutex_lock` always return 0. No C library promises this; a hook meeting it together with
  the contract above is the hypothesis under which a caller's failure branches are unreachable.
-/

namespace Libc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- What a C library keeps for POSIX threads, seen from one thread. -/
structure Pthread where
  /-- The `pthread_once_t` at `o` after its routine has completed. -/
  onceDone : BitVec 64 → SepProp
  /-- The thread-specific data key `k`, created with destructor `d`, whose value for the calling
  thread is `v`. -/
  tsd : BitVec 32 → BitVec 64 → BitVec 64 → SepProp
  /-- The mutex at `m`, unlocked. -/
  mutexUnlocked : BitVec 64 → SepProp
  /-- The mutex at `m`, locked by the calling thread. -/
  mutexLocked : BitVec 64 → SepProp
  /-- `sizeof(pthread_mutex_t)`. -/
  mutexBytes : Nat
  /-- `PTHREAD_MUTEX_INITIALIZER`: `mutexBytes` zero bytes are an unlocked mutex. -/
  mutex_init : ∀ m : BitVec 64, (m ↦ₛ List.replicate mutexBytes 0#8) ⊢ mutexUnlocked m

/-- The contract of `pthread_once(o, init)` for the interface `T`, where `init` (at `fn`) turns `P`
into `Q`; ghost `(o, fn, first)`: `first` when `o` holds `PTHREAD_ONCE_INIT` (`0`), and then `P` is
owned and `Q` results; otherwise `o` is done and nothing changes. Returns 0. -/
def onceSpec (T : Pthread) (P Q : SepProp) : Spec (BitVec 64 × BitVec 64 × Bool) :=
  cExtern
    (fun (o, fn, _) s => s.readReg64 .x0 = o ∧ s.readReg64 .x1 = fn)
    (fun (o, _, first) => if first then (o ↦₃₂ 0#32) ∗ P else T.onceDone o)
    (fun (o, _, first) sf =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗ T.onceDone o ∗ (if first then Q else emp))

/-- The contract of `pthread_key_create(kp, d)` for `T`; ghost `(kp, d)`. -/
def keyCreateSpec (T : Pthread) : Spec (BitVec 64 × BitVec 64) :=
  cExtern
    (fun (kp, d) s => s.readReg64 .x0 = kp ∧ s.readReg64 .x1 = d)
    (fun (kp, _) => memRegion kp 4)
    (fun (kp, d) sf =>
      let r := sf.readReg32 .x0
      if r = 0#32 then ∃∗ k : BitVec 32, (kp ↦₃₂ k) ∗ T.tsd k d 0#64
      else memRegion kp 4)

/-- The contract of `pthread_getspecific(k)` for `T`; ghost `(k, d, v)`. -/
def getSpecificSpec (T : Pthread) : Spec (BitVec 32 × BitVec 64 × BitVec 64) :=
  cExtern
    (fun (k, _, _) s => s.readReg32 .x0 = k)
    (fun (k, d, v) => T.tsd k d v)
    (fun (k, d, v) sf => ⌜sf.readReg64 .x0 = v⌝ ∗ T.tsd k d v)

/-- The contract of `pthread_setspecific(k, v')` for `T`; ghost `(k, d, v, v')`, `v` the old
value. -/
def setSpecificSpec (T : Pthread) : Spec (BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) :=
  cExtern
    (fun (k, _, _, v') s => s.readReg32 .x0 = k ∧ s.readReg64 .x1 = v')
    (fun (k, d, v, _) => T.tsd k d v)
    (fun (k, d, v, v') sf =>
      let r := sf.readReg32 .x0
      if r = 0#32 then T.tsd k d v' else T.tsd k d v)

/-- The contract of `pthread_mutex_lock(m)` for `T`, on a mutex the calling thread does not hold;
ghost `m`. -/
def mutexLockSpec (T : Pthread) : Spec (BitVec 64) :=
  cExtern
    (fun m s => s.readReg64 .x0 = m)
    (fun m => T.mutexUnlocked m)
    (fun m sf => if sf.readReg32 .x0 = 0#32 then T.mutexLocked m else T.mutexUnlocked m)

/-- The contract of `pthread_mutex_unlock(m)` for `T`, on a mutex the calling thread holds;
ghost `m`. Returns 0. -/
def mutexUnlockSpec (T : Pthread) : Spec (BitVec 64) :=
  cExtern
    (fun m s => s.readReg64 .x0 = m)
    (fun m => T.mutexLocked m)
    (fun m sf => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ T.mutexUnlocked m)

/-- `keyCreateSpec` for a reliable implementation: returns 0. -/
def keyCreateNoFailSpec (T : Pthread) : Spec (BitVec 64 × BitVec 64) :=
  let s := keyCreateSpec T
  { s with post := fun g s0 sf => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ s.post g s0 sf }

/-- `setSpecificSpec` for a reliable implementation: returns 0. -/
def setSpecificNoFailSpec (T : Pthread) : Spec (BitVec 32 × BitVec 64 × BitVec 64 × BitVec 64) :=
  let s := setSpecificSpec T
  { s with post := fun g s0 sf => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ s.post g s0 sf }

/-- `mutexLockSpec` for a reliable implementation: returns 0. -/
def mutexLockNoFailSpec (T : Pthread) : Spec (BitVec 64) :=
  let s := mutexLockSpec T
  { s with post := fun g s0 sf => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ s.post g s0 sf }

end Libc



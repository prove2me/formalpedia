-- Prove2me | Definitions.hex_15.hex_15.Def_ChachaPolyCt_Pthread
-- name    : ChachaPolyCt_Pthread
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:28:33.117296+00:00
-- url     : https://prove2.me/theorems/15157ea2-642b-5fce-8a0e-be18f20468eb
-- title:
--   musl's single-threaded pthread calls under BoringSSL's thread-local storage (PthreadOk)
-- statement:
--   `PthreadOk prog` gives a leaf contract (`PlainCall`, bundle `ChachaPolyCt_Leaf`) for each musl 1.2.5 pthread function BoringSSL's `crypto/thread_pthread.cc` calls, as a single-threaded process runs it. The data involved (flags, keys, pointers) are public, so the contracts are functional; every call may leave secrets only where `pthSecOut` says (the caller-saved registers except `x0`, the flags, the stack below the entry `sp`).
--   - **Layouts.** The thread's `tsd` pointer is the word at `TPIDR_EL0 - 88` (`tsdPtrAddr`) and `tsd_used` the byte at `TPIDR_EL0 - 150` (`tsdUsedAddr`); `keys` (128 destructor words), `next_key` and `key_lock` (56 bytes) are `KeyBytes`; a mutex is 40 bytes, type in the low four bits of word 0, lock word at 4, waiter count at 8.
--   - **Keys.** `firstFreeKey K nk`: the first zero entry of `keys` from `next_key` on, cyclically. `KeysReady`: the key machinery writable and public, `key_lock` zero, `next_key < 128`, the `tsd` pointer null or `__pthread_tsd_main`. `KeyEffect`/`KeyCreated`: the key taken and stored (its destructor, `nodtor` for null), `next_key` set to it, `tsd` set to `__pthread_tsd_main`, return 0; or `EAGAIN` (11) and nothing taken when all 128 are used.
--   - **Calls.** `onceDone`: `pthread_once` with the control word 2 returns 0. `onceInit`: the first `pthread_once(&g_thread_local_init_once, thread_local_init)` runs `thread_local_init`, creating a key with destructor `thread_local_destructor` into `g_thread_local_key` and recording success in `g_thread_local_key_created`, then sets the control word to 2. `keyCreate`, `getSpecific` (word `k` of the `tsd` array, `k < 128`), `setSpecific` (stores the word; sets bit 0 of `tsd_used` if it changed), `mutexLock` (a free normal mutex: lock word 0 to 16) and `mutexUnlock` (held, no waiters: 16 to 0), both on a 4-byte aligned mutex (the lock word is taken with exclusive accesses, which fault when misaligned), each returning 0.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/thread (the functions BoringSSL calls)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

/-!
# musl's single-threaded pthread layer under BoringSSL's thread-local storage (milestone M4)

BoringSSL keeps each thread's error queue in thread-local storage (`crypto/thread_pthread.cc`):
`CRYPTO_get_thread_local` and `CRYPTO_set_thread_local` call `pthread_once` (whose routine,
`thread_local_init`, calls `pthread_key_create`), `pthread_getspecific` (`tss_get` in this
binary), `pthread_setspecific`, and `pthread_mutex_lock`/`_unlock` on `g_destructors_lock`. These
contracts state what musl 1.2.5 does for a single-threaded process (`src/thread/`): no waiting, no
system call. All the objects involved hold public data (flags, keys, pointers), so the contracts
are functional, with constant time following from the public arguments.

Layouts (musl 1.2.5, AArch64): the thread's `tsd` pointer is the word at `TPIDR_EL0 - 88` and
`tsd_used` the byte at `TPIDR_EL0 - 150` (`struct pthread` 200 bytes below the thread pointer,
fields at 112 and 50); `keys` is 128 destructor pointers, `next_key` the 32-bit index where
`pthread_key_create` starts its search, `key_lock` the 56-byte `pthread_rwlock_t` guarding them;
a `pthread_mutex_t` is 40 bytes, its type in the low four bits of the word at 0 and its lock word at
4 (`EBUSY`, 16, when a normal mutex is held), its waiter count at 8.

Executed before stating (`checks/calls/check_sys.py`, the pilot's `callprobe`): every call of
these functions on the battery.
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses (`nm` of `driver/script.elf`) -/

def pthreadOnceAddr : BitVec 64 := 0x100e630#64
def keyCreateAddr : BitVec 64 := 0x100dc5c#64
def getSpecificAddr : BitVec 64 := 0x100dc48#64
def setSpecificAddr : BitVec 64 := 0x100e918#64
def mutexLockAddr : BitVec 64 := 0x100dd14#64
def mutexUnlockAddr : BitVec 64 := 0x100e308#64

/-- `keys`, `next_key`, `key_lock`, and `nodtor` (the destructor `pthread_key_create` stores for
a null one). -/
def keysAddr : BitVec 64 := 0x1011a18#64
def nextKeyAddr : BitVec 64 := 0x1011e18#64
def keyLockAddr : BitVec 64 := 0x10119e0#64
def nodtorAddr : BitVec 64 := 0x100dc58#64

/-- BoringSSL's `g_thread_local_init_once`, `g_thread_local_key_created`, `g_thread_local_key`,
and the routine `thread_local_init` and the destructor `thread_local_destructor`. -/
def tlOnceAddr : BitVec 64 := 0x1011020#64
def tlKeyCreatedAddr : BitVec 64 := 0x1011024#64
def tlKeyAddr : BitVec 64 := 0x1011028#64
def tlInitAddr : BitVec 64 := 0x1006724#64
def tlDestructorAddr : BitVec 64 := 0x1006834#64

/-- The thread's `tsd` pointer word and `tsd_used` byte, for the thread pointer `tp`. -/
def tsdPtrAddr (tp : BitVec 64) : BitVec 64 := tp - 88#64
def tsdUsedAddr (tp : BitVec 64) : BitVec 64 := tp - 150#64

/-! ## The key table -/

/-- The key `pthread_key_create` takes when `keys` holds the destructors `K` (128 words) and
`next_key` holds `nk`: the first free entry from `nk` on, cyclically; `none` when all are taken. -/
def firstFreeKey (K : List Nat) (nk : Nat) : Option Nat :=
  ((List.range 128).map fun i => (nk + i) % 128).find? fun j => K.getD j 0 = 0

/-- The 128 destructor words of `keys` in `m`. -/
def keysOf (m : Memory) : List Nat :=
  (List.range 128).map fun j => readLe m (keysAddr + BitVec.ofNat 64 (8 * j)) 8

/-- The key machinery's bytes: `keys`, `next_key`, `key_lock`. -/
def KeyBytes (a : BitVec 64) : Prop :=
  InRange keysAddr 1024 a ∨ InRange nextKeyAddr 4 a ∨ InRange keyLockAddr 56 a

/-- The key machinery as one thread leaves it between calls: its bytes writable and public,
`key_lock` free (all zero), `next_key < 128`, and the thread's `tsd` pointer null or
`__pthread_tsd_main` (writable, public). -/
def KeysReady (sec : Secrets) (s : State) : Prop :=
  (∀ a, KeyBytes a ∨ InRange (tsdPtrAddr s.tpidrEl0) 8 a → IsRw s.mem a ∧ ¬ sec.mem a) ∧
  (∀ a, InRange (tsdPtrAddr s.tpidrEl0) 8 a → ¬ KeyBytes a) ∧
  (∀ j < 56, s.mem.read8 (keyLockAddr + BitVec.ofNat 64 j) = 0#8) ∧
  readLe s.mem nextKeyAddr 4 < 128 ∧
  (readLe s.mem (tsdPtrAddr s.tpidrEl0) 8 = 0 ∨
    readLe s.mem (tsdPtrAddr s.tpidrEl0) 8 = muslTsdAddr.toNat)

/-- `pthread_key_create`'s effect on memory from `s₀` to `s` with key cell `k` and destructor
`dtor` (`nodtor` for null): the key it took; `key_lock` free again; `tsd` set to
`__pthread_tsd_main` if it was null. -/
def KeyEffect (k dtor : BitVec 64) (s₀ s : State) : Prop :=
  let d := if dtor = 0#64 then nodtorAddr else dtor
  readLe s.mem (tsdPtrAddr s.tpidrEl0) 8 = muslTsdAddr.toNat ∧
  (∀ j < 56, s.mem.read8 (keyLockAddr + BitVec.ofNat 64 j) = 0#8) ∧
  match firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4) with
  | some j =>
    readLe s.mem k 4 = j ∧ readLe s.mem nextKeyAddr 4 = j ∧
    keysOf s.mem = (keysOf s₀.mem).set j d.toNat
  | none =>
    readLe s.mem nextKeyAddr 4 = readLe s₀.mem nextKeyAddr 4 ∧
    keysOf s.mem = keysOf s₀.mem

/-- `pthread_key_create`'s effect and its return value: 0 when it took a key, `EAGAIN` (11) when
all 128 were taken. -/
def KeyCreated (k dtor : BitVec 64) (s₀ s : State) : Prop :=
  KeyEffect k dtor s₀ s ∧
  retInt s = (if (firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4)).isSome then 0#32
    else 11#32)

/-! ## The contracts -/

/-- The public arguments of these calls. -/
structure PthArgs where
  a0 : BitVec 64
  a1 : BitVec 64
  /-- The thread pointer (`TPIDR_EL0`). -/
  tp : BitVec 64
  /-- `pthread_setspecific`: the thread's `tsd` pointer. -/
  tsd : BitVec 64

/-- Word `k` of the `tsd` array at `tsd`. -/
def tsdWord (tsd k : BitVec 64) : BitVec 64 := tsd + BitVec.ofNat 64 (8 * k.toNat)

/-- Stack bytes below `sp` any of these calls may use (ours; measured at most 192). -/
def pthStackNeed : Nat := 1024

def pthShape (nregs : Nat) (outs : List Buf) (p : PlainArgs PthArgs) : PlainShape :=
  { args := [p.arg.a0, p.arg.a1].take nregs, nregs, ins := [], outs, need := pthStackNeed }

/-- The buffer `x` lies below `2^64` (its loads do not wrap) and its bytes are readable and
public. -/
def PubBytes (sec : Secrets) (s : State) (x : Buf) : Prop :=
  x.1.toNat + x.2 ≤ 2 ^ 64 ∧ ∀ a, InBuf x a → IsReadable s.mem a ∧ ¬ sec.mem a

/-- The buffer `x` a call reads is `PubBytes` and apart from the stack below `sp` the call may use
(which it may overwrite before reading it). -/
def PubIn (p : PlainArgs PthArgs) (s : State) (x : Buf) : Prop :=
  PubBytes p.sec s x ∧ ∀ a, InBuf x a → ¬ stackBelow p.stackLo s.sp a

/-- The key machinery's outputs: `keys`, `next_key`, `key_lock`, the thread's `tsd` word. -/
def keyOuts (tp : BitVec 64) : List Buf :=
  [(keysAddr, 1024), (nextKeyAddr, 4), (keyLockAddr, 56), (tsdPtrAddr tp, 8)]

/-- The secrets after these calls: the caller's, the caller-saved registers except `x0`, the
flags, the stack below the entry `sp`. -/
def pthSecOut (p : PlainArgs PthArgs) (s₀ : State) : Secrets :=
  Secrets.afterCall p.sec (fun i => i = 0#5) (stackBelow p.stackLo s₀.sp)

/-- The pthread layer over `prog`. -/
structure PthreadOk (prog : Program) : Prop where
  /-- `pthread_once(ctl, fn)` with `*ctl = 2` (done): returns 0, writes nothing. -/
  onceDone : PlainCall prog pthreadOnceAddr (pthShape 2 [])
    (fun p s => PubIn p s (p.arg.a0, 4) ∧ readLe s.mem p.arg.a0 4 = 2)
    pthSecOut (fun _ _ s => retInt s = 0#32)
  /-- `pthread_once(&g_thread_local_init_once, thread_local_init)` the first time (`*ctl = 0`,
  `g_thread_local_key_created = 0`), the key machinery ready: runs `thread_local_init`, which
  creates a key with destructor `thread_local_destructor` into `g_thread_local_key` and records
  whether that succeeded in `g_thread_local_key_created`; then `*ctl = 2`; returns 0. -/
  onceInit : PlainCall prog pthreadOnceAddr
    (fun p => pthShape 2 ((tlOnceAddr, 12) :: keyOuts p.arg.tp) p)
    (fun p s => s.tpidrEl0 = p.arg.tp ∧ p.arg.a0 = tlOnceAddr ∧ p.arg.a1 = tlInitAddr ∧
      PubBytes p.sec s (tlOnceAddr, 12) ∧ readLe s.mem tlOnceAddr 8 = 0 ∧
      (∀ a, InRange tlOnceAddr 12 a → IsRw s.mem a ∧ ¬ InRange (tsdPtrAddr p.arg.tp) 8 a) ∧
      KeysReady p.sec s)
    pthSecOut
    (fun _ s₀ s => retInt s = 0#32 ∧ readLe s.mem tlOnceAddr 4 = 2 ∧
      KeyEffect tlKeyAddr tlDestructorAddr s₀ s ∧
      readLe s.mem tlKeyCreatedAddr 4 =
        (if (firstFreeKey (keysOf s₀.mem) (readLe s₀.mem nextKeyAddr 4)).isSome then 1 else 0))
  /-- `pthread_key_create(k, dtor)`, the key machinery ready and the 4-byte cell `k` writable,
  public and disjoint from it: takes the first free key from `next_key` (`KeyCreated`), or returns
  `EAGAIN` (11) when all 128 are taken. -/
  keyCreate : PlainCall prog keyCreateAddr
    (fun p => pthShape 2 ((p.arg.a0, 4) :: keyOuts p.arg.tp) p)
    (fun p s => s.tpidrEl0 = p.arg.tp ∧ KeysReady p.sec s ∧
      (∀ a, InRange p.arg.a0 4 a → ¬ KeyBytes a ∧ ¬ p.sec.mem a ∧ ¬ InRange (tsdPtrAddr p.arg.tp) 8 a))
    pthSecOut
    (fun p s₀ s => KeyCreated p.arg.a0 p.arg.a1 s₀ s)
  /-- `pthread_getspecific(k)` (`tss_get`), `k < 128`, the thread's `tsd` array readable and
  public: returns its word `k`. -/
  getSpecific : PlainCall prog getSpecificAddr (pthShape 1 [])
    (fun p s => s.tpidrEl0 = p.arg.tp ∧ p.arg.a0.toNat < 128 ∧
      PubIn p s (tsdPtrAddr p.arg.tp, 8) ∧
      PubIn p s (BitVec.ofNat 64 (readLe s.mem (tsdPtrAddr p.arg.tp) 8) +
        BitVec.ofNat 64 (8 * p.arg.a0.toNat), 8))
    pthSecOut
    (fun p s₀ s => (s.regs.read 0).toNat =
      readLe s₀.mem (BitVec.ofNat 64 (readLe s₀.mem (tsdPtrAddr p.arg.tp) 8) +
        BitVec.ofNat 64 (8 * p.arg.a0.toNat)) 8)
  /-- `pthread_setspecific(k, v)`, `k < 128`, word `k` of the `tsd` array writable and public,
  disjoint from the `tsd` pointer and `tsd_used`: stores `v` there; if the word changed, sets bit 0
  of `tsd_used`; returns 0. -/
  setSpecific : PlainCall prog setSpecificAddr
    (fun p => pthShape 2 [(tsdWord p.arg.tsd p.arg.a0, 8), (tsdUsedAddr p.arg.tp, 1)] p)
    (fun p s => s.tpidrEl0 = p.arg.tp ∧ p.arg.a0.toNat < 128 ∧
      readLe s.mem (tsdPtrAddr p.arg.tp) 8 = p.arg.tsd.toNat ∧
      PubIn p s (tsdPtrAddr p.arg.tp, 8) ∧
      PubBytes p.sec s (tsdWord p.arg.tsd p.arg.a0, 8) ∧
      PubBytes p.sec s (tsdUsedAddr p.arg.tp, 1) ∧
      (∀ a, InRange (tsdWord p.arg.tsd p.arg.a0) 8 a →
        ¬ InRange (tsdPtrAddr p.arg.tp) 8 a ∧ ¬ InRange (tsdUsedAddr p.arg.tp) 1 a) ∧
      (∀ a, InRange (tsdUsedAddr p.arg.tp) 1 a → ¬ InRange (tsdPtrAddr p.arg.tp) 8 a))
    (fun p s₀ => pthSecOut p s₀)
    (fun p s₀ s => retInt s = 0#32 ∧ readLe s.mem (tsdWord p.arg.tsd p.arg.a0) 8 = p.arg.a1.toNat ∧
      s.mem.read8 (tsdUsedAddr p.arg.tp) =
        (if readLe s₀.mem (tsdWord p.arg.tsd p.arg.a0) 8 = p.arg.a1.toNat
         then s₀.mem.read8 (tsdUsedAddr p.arg.tp)
         else s₀.mem.read8 (tsdUsedAddr p.arg.tp) ||| 1#8))
  /-- `pthread_mutex_lock(m)` of a free normal mutex (type bits 0, lock word 0), 4-byte aligned
  (the lock word is taken with exclusive accesses, which fault when misaligned), its 40 bytes
  public: sets the lock word to 16; returns 0. -/
  mutexLock : PlainCall prog mutexLockAddr (fun p => pthShape 1 [(p.arg.a0 + 4#64, 4)] p)
    (fun p s => p.arg.a0.toNat % 4 = 0 ∧ PubIn p s (p.arg.a0, 40) ∧
      (readLe s.mem p.arg.a0 4) % 16 = 0 ∧ readLe s.mem (p.arg.a0 + 4#64) 4 = 0)
    pthSecOut
    (fun p _ s => retInt s = 0#32 ∧ readLe s.mem (p.arg.a0 + 4#64) 4 = 16)
  /-- `pthread_mutex_unlock(m)` of a normal mutex this thread holds (lock word 16, no waiters),
  4-byte aligned, its 40 bytes public: sets the lock word to 0; returns 0. -/
  mutexUnlock : PlainCall prog mutexUnlockAddr (fun p => pthShape 1 [(p.arg.a0 + 4#64, 4)] p)
    (fun p s => p.arg.a0.toNat % 4 = 0 ∧ PubIn p s (p.arg.a0, 40) ∧
      (readLe s.mem p.arg.a0 4) % 16 = 0 ∧
      readLe s.mem (p.arg.a0 + 4#64) 4 = 16 ∧ readLe s.mem (p.arg.a0 + 8#64) 4 = 0)
    pthSecOut
    (fun p _ s => retInt s = 0#32 ∧ readLe s.mem (p.arg.a0 + 4#64) 4 = 0)

end ChachaPolyCt



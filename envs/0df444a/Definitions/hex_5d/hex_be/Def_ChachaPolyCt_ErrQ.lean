-- Prove2me | Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
-- name    : ChachaPolyCt_ErrQ
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:22:54.318856+00:00
-- url     : https://prove2.me/theorems/5dbec317-5496-5a19-bdbe-d54dadc09a87
-- title:
--   BoringSSL's error queue as a constant-time family of calls (ErrOk)
-- statement:
--   `ErrOk prog HInv EInv` says that `EInv` represents BoringSSL's per-thread error queue over the allocator representation `HInv`, and that `ERR_put_error`, `ERR_get_error` and `ERR_clear_error` meet constant-time contracts over it. `EInv env O Q s` reads: in state `s` the queue holds the packed error codes `Q`, oldest first, and owns the heap blocks `O` (none before first use; afterwards the 400-byte `ERR_STATE` and the thread-local pointer table, allocated by the first of the three calls).
--   - `ErrStatic`: BoringSSL's thread-local statics, musl's thread-specific-data tables and the main thread's `tsd` pointer and `tsd_used` byte, all fixed `.bss` ranges (the thread pointer is fixed by the shared environment, bundle `ChachaPolyCt_Calls`); `ErrInit`: `EnvOk` and these as `__init_libc` leaves them (zero, `tsd` null or `__pthread_tsd_main`).
--   - `errPack lib reason` $= (lib \bmod 256) \cdot 2^{24} + (reason \bmod 4096)$ (`ERR_PACK`); `errPush Q c`: `c` appended, keeping the 15 most recent (`crypto/err/err.cc`: a ring of 16 entries).
--   - `ErrFrame`: other code leaves the queue's statics and blocks unchanged (permission, VM metadata and bytes) and the thread pointer; memory elsewhere may change in any way, its mappings included. The first use costs two small allocator blocks (`errFirstPhys`, `errFirstCount`, `errFirstBytes`): a call asks these credits only while the queue owns no blocks, and they are charged only when the call allocated; the stack (`StackOk`, off the image) is in `others`; the post keeps the permissions of every live block, the queue's included; the blocks it allocated are the call's public output.
--   - The queue's contents are public: they are error codes the driver's public script determines. After a call the caller-saved registers except `x0` and the stack below the entry `sp` may hold secrets (`errSecOut`): the queue and the allocator save callee-saved registers there.
--
--   `include/openssl/err.h`: “ERR_put_error adds an error to the error queue, dropping the least recent error if necessary for space reasons.” The queue holds at most 15 errors because `crypto/err/err.cc` keeps them in a ring of `ERR_NUM_ERRORS = 16` entries.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/err/err.cc, crypto/thread_pthread.cc

import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap

/-!
# The error-queue family: BoringSSL's per-thread error queue in the driver

`ErrOk prog HInv EInv` says that `EInv` represents BoringSSL's error queue over the allocator
representation `HInv` (any `HInv` meeting `HeapOk`), and that `ERR_put_error`, `ERR_get_error` and
`ERR_clear_error` meet constant-time contracts over it. Milestone M15 states
`∀ k, KernelOk k → ∀ HInv, HeapOk (kernelProgram k) HInv → ∃ EInv, ErrOk (kernelProgram k) HInv EInv`.

`EInv env O Q s` reads: in state `s`, the queue holds the packed error codes `Q` (oldest first) and
owns the heap blocks `O` (empty before first use; afterwards the `ERR_STATE` block and the
thread-local pointer table, which `err_get_state` allocates on the first call of any of the three).

Source: `crypto/err/err.cc` and `crypto/thread_pthread.cc` of the BoringSSL tree the driver links.
The queue is a ring of `ERR_NUM_ERRORS = 16` entries holding at most 15 errors: `ERR_put_error`
drops the oldest when full. Only the error queue uses BoringSSL's thread-local storage in this
program (the callers of `CRYPTO_get_thread_local` and `CRYPTO_set_thread_local` are the three
functions here), which goes through musl's `pthread_once`, `pthread_key_create` and
`pthread_setspecific`.
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses (`nm` of `driver/script.elf`) -/

/-- `ERR_put_error`. -/
def errPutAddr : BitVec 64 := 0x1004f38#64
/-- `ERR_get_error`. -/
def errGetAddr : BitVec 64 := 0x1004d34#64
/-- `ERR_clear_error`. -/
def errClearAddr : BitVec 64 := 0x1004dd4#64

/-- BoringSSL's thread-local statics: `g_thread_local_init_once`, `g_thread_local_key_created`,
`g_thread_local_key`, `g_destructors`, `g_destructors_lock` (0x60 bytes from 0x1011020). -/
def bsslThreadLocalAddr : BitVec 64 := 0x1011020#64
/-- musl's `__pthread_tsd_main`, `key_lock`, `keys` and `next_key` (0x840 bytes from 0x10115e0). -/
def muslTsdAddr : BitVec 64 := 0x10115e0#64

/-- The queue's static data: BoringSSL's thread-local statics, musl's thread-specific-data
tables, and the main thread's `tsd` pointer and the byte holding `tsd_used` (in its descriptor, at
fixed addresses: `EnvOk` fixes the thread pointer). -/
def ErrStatic (a : BitVec 64) : Prop :=
  InRange bsslThreadLocalAddr 0x60 a ∨ InRange muslTsdAddr 0x840 a ∨
  InRange tdTsdAddr 8 a ∨ InRange tdTsdUsedAddr 1 a

/-- The queue's start state, as `__init_libc` leaves it: the shared environment (`EnvOk`); its
static data all zero except possibly `tsd`, which is null or `__pthread_tsd_main`. -/
def ErrInit (s : State) : Prop :=
  EnvOk s ∧
  (∀ a, ErrStatic a → ¬ InRange tdTsdAddr 8 a → s.mem.read8 a = 0#8) ∧
  (readLe s.mem tdTsdAddr 8 = 0 ∨ readLe s.mem tdTsdAddr 8 = muslTsdAddr.toNat)

/-- `ERR_PACK(lib, reason)`. -/
def errPack (lib reason : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((lib % 256) * 2 ^ 24 + reason % 4096)

/-- The queue after `ERR_put_error` of `c`: appended, dropping the oldest beyond 15. -/
def errPush (Q : List (BitVec 32)) (c : BitVec 32) : List (BitVec 32) :=
  if Q.length < 15 then Q ++ [c] else (Q ++ [c]).drop 1

/-- Credits the first use spends: two small blocks (`ERR_STATE`, 400 bytes, and the pointer
table, 40 bytes). -/
def errFirstPhys : Nat := 2 * mallocPhysCost 400
def errFirstCount : Nat := 2 * mapCountCost 400
def errFirstBytes : Nat := 2 * mapByteCost 400

/-- Stack bytes below `sp` any queue call may use, its allocator calls included (ours). -/
def errStackNeed : Nat := 16384

/-- What other code may do without disturbing the queue: leave the queue's static data and owned
blocks unchanged (permission, VM metadata and byte) and the thread pointer unchanged. Memory
elsewhere may change in any way, its mappings included (an allocator call between two queue calls
may map or unmap its own groups). -/
def ErrFrame (O : Live) (s s' : State) : Prop :=
  (∀ a, (ErrStatic a ∨ InLive O a) →
    s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a ∧
      s'.mem.read8 a = s.mem.read8 a) ∧
  s'.tpidrEl0 = s.tpidrEl0

/-- The public parameter of a queue call. -/
structure ErrArgs where
  sec : Secrets
  L : Live
  R : Nat
  b : Nat
  n : Nat
  t : Nat
  O : Live
  Q : List (BitVec 32)
  /-- `ERR_put_error`'s `library` and `reason` (`x0`, `x2`). -/
  lib : Nat
  reason : Nat
  stackLo : BitVec 64

/-- The precondition common to the queue's calls at `s`: both representations hold, the queue's
blocks are live, while the queue owns no blocks the credits cover its first use, the caller's
secret memory is in live blocks outside the queue's or in `others`, `x30` is public
(`ERR_put_error` also asks its argument registers `x0`–`x4` to be), and the stack has
`errStackNeed` bytes below `sp` (`StackOk`), all in `others`. -/
def ErrCallPre (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv)
    (p : ErrArgs) (s : State) : Prop :=
  HInv env p.L p.R p.b p.n p.t s ∧ EInv env p.O p.Q s ∧ (∀ e ∈ p.O, e ∈ p.L) ∧
  (p.O = [] → errFirstPhys ≤ p.b ∧ errFirstCount ≤ p.n ∧ errFirstBytes ≤ p.t) ∧ 400 ≤ p.R ∧
  (∀ a, p.sec.mem a →
    (InLive p.L a ∧ ¬ InLive p.O a) ∨ env.others a) ∧
  ¬ p.sec.regs 30 ∧
  StackOk p.stackLo errStackNeed s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a

/-- The postcondition common to the queue's calls, with the new queue `Q'` and the blocks `N` the
call allocated (the queue's first use; none once it owns blocks), shared by the two runs: both
representations hold, with the credits of a first use spent if it allocated, an AAPCS64 return,
memory unchanged outside the allocator's memory, the queue's statics and blocks, the stack below
`sp` and `errno`, and the permissions of `others` and of every live block, the queue's included,
unchanged. -/
def ErrCallPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv)
    (p : ErrArgs) (Q' : List (BitVec 32)) (N : Live) (s₀ s : State) : Prop :=
  HeapCallPost env p.L p.stackLo (fun a => ErrStatic a ∨ InLive p.O a) (fun _ => False) s₀ s ∧
  (p.O ≠ [] → N = []) ∧
  (∀ e ∈ N, FreshBlock env.others p.L s.mem e.1 e.2) ∧
  let first := if N = [] then 0 else 1
  HInv env (p.L ++ N) p.R (p.b - first * errFirstPhys) (p.n - first * errFirstCount)
    (p.t - first * errFirstBytes) s ∧
  EInv env (p.O ++ N) Q' s

/-- The secrets after a queue call: the caller's, plus the caller-saved registers except `x0` and the
stack below the entry `sp` (where the queue and the allocator save callee-saved registers). -/
def errSecOut (p : ErrArgs) (s₀ : State) : Secrets :=
  Secrets.afterCall p.sec (fun i => i = 0#5) (stackBelow p.stackLo s₀.sp)

/-- The error-queue family over the program `prog` and the allocator representation `HInv`. -/
structure ErrOk (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) : Prop where
  /-- Start: from a start state, the queue is empty and owns no blocks. -/
  init : ∀ env s, ErrInit s → EInv env [] [] s
  /-- Other code's work that leaves the queue's statics and blocks alone keeps the queue. -/
  frame : ∀ env O Q s s', EInv env O Q s → ErrFrame O s s' → EInv env O Q s'
  /-- At most 15 errors; at most two owned blocks. -/
  bound : ∀ env O Q s, EInv env O Q s → Q.length ≤ 15 ∧ O.length ≤ 2
  /-- `ERR_put_error(lib, unused, reason, file, line)`, not the `errno` case
  (`lib = ERR_LIB_SYS = 2` with `reason = 0`): pushes `ERR_PACK(lib, reason)`. The `int` and
  `uint32_t` arguments and result are the low 32 bits of their registers (AAPCS64). -/
  put : ∀ env, CtCallOut prog errPutAddr
    (fun p s => ErrCallPre HInv EInv env p s ∧
      (s.regs.read 0).setWidth 32 = BitVec.ofNat 32 p.lib ∧
      (s.regs.read 2).setWidth 32 = BitVec.ofNat 32 p.reason ∧
      p.lib < 2 ^ 32 ∧ p.reason < 2 ^ 32 ∧ ¬ (p.lib = 2 ∧ p.reason = 0) ∧
      ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ p.sec.regs i)
    (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
    (fun p N s₀ s => ErrCallPost HInv EInv env p (errPush p.Q (errPack p.lib p.reason)) N s₀ s)
  /-- `ERR_get_error()`: returns the oldest code (0 if none) and removes it. -/
  get : ∀ env, CtCallOut prog errGetAddr
    (fun p s => ErrCallPre HInv EInv env p s)
    (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
    (fun p N s₀ s => ErrCallPost HInv EInv env p p.Q.tail N s₀ s ∧
      (s.regs.read 0).setWidth 32 = p.Q.head?.getD 0#32)
  /-- `ERR_clear_error()`: empties the queue. -/
  clear : ∀ env, CtCallOut prog errClearAddr
    (fun p s => ErrCallPre HInv EInv env p s)
    (fun p => p.sec) (fun p _ s₀ _ => errSecOut p s₀)
    (fun p N s₀ s => ErrCallPost HInv EInv env p [] N s₀ s)

end ChachaPolyCt



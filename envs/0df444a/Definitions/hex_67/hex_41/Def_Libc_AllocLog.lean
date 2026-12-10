-- Prove2me | Definitions.hex_67.hex_41.Def_Libc_AllocLog
-- name    : Libc_AllocLog
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-07T04:10:10.549874+00:00
-- url     : https://prove2.me/theorems/6741e498-0d07-5519-b205-7e5ecaccb755
-- title:
--   Contracts of malloc, calloc and free with an allocation log (allocator v2)
-- statement:
--   Hook contracts for the C allocator on DeepMind's AArch64 semantics, a second version of bundle [`Libc_Malloc`](https://prove2.me/theorems/3ce2a4fe-3e08-5593-8958-b37d8412d5e9) in the same `cExtern` form (DeepMind's hook contracts of bundle [`Musl_ExternHooks`](https://prove2.me/theorems/513547f7-bc1f-4d66-97b2-c179ed8421c0): the hook may use 4096 bytes below the stack pointer it is entered with, and must return with the AAPCS64 callee-saved registers restored).
--   - **Events.** `AllocEv`: `malloc p n`, a block of $n$ bytes at $p$ handed out, or `free p bs`, the block at $p$ released while holding the bytes `bs`. Each is recorded in the execution trace (`State.trace`) as a `TraceEvent.userDefined` event with tag `libc.malloc` (the address and the size, 8 little-endian bytes each) or `libc.free` (the address, then the freed bytes); `allocLog tr` reads the allocator events of a trace back, in order. `liveAfter L p = some n` when the last event at $p$ in the log $L$ is `malloc p n`.
--   - **The allocator.** `Allocator`: `pool L`, the allocator's own memory after the log $L$ (its bookkeeping, owned by the caller of the hooks); `live p n`, the token of a live block of $n$ bytes at $p$, which never wraps past $2^{64}$; `fits L n`, after the log $L$ a request for $n$ bytes is served. `blockWith A p bs`: a block holding `bs` at a non-null, 16-aligned $p$ (`Libc.mallocAlign`), the token and the bytes below $2^{48}$ (`UserSpace.within`); `block A p n`: one of $n$ bytes of unspecified content.
--   - **Contracts.** `mallocSpec A ea` (`errno` at `ea`): from the pool after the entry trace's log, either a block at a fresh $p$ (not live in the log) with the trace extended by `malloc p n` and the pool after the extended log, or `NULL` with the trace and pool unchanged, allowed only when $n = 0$ or the request does not fit, with `errno` nonzero when $n \ne 0$; the process may end for lack of memory (`Spec.allowOomWhen`) only when the request does not fit. `callocSpec`: the same for $m \cdot k$ bytes, the block zero, and `NULL` with `ENOMEM` when $m \cdot k \ge 2^{64}$; `NULL` with a nonzero product sets `errno` nonzero. `freeSpec A`: `free(NULL)` changes nothing; otherwise the caller hands in the token and the bytes `bs` of a block, and the trace gains `free p bs`. `free` never fails and leaves `errno` alone.
--   - **Leak accounting.** `Blocks`: a list of (address, size). `Replays live L out`: replaying $L$ from the live sizes `live` ends at `out`, each `malloc` at an address not live at that point, each `free` at a live address with the block's size. `NetLog B L B'`: from exactly the blocks $B$ the events $L$ leave exactly $B'$, no address twice in either. `FreshAfter L0 L`: each `malloc` of $L$ is fresh in the whole log $L_0$ followed by $L$'s earlier events. `LogsNet s0 sf B B'`: the trace of `sf` is that of `s0` followed by allocator events $L$ only, fresh after `s0`'s log, with `NetLog B L B'`. `FitsSeq A L ns`: requests for the sizes `ns`, made one after another, are all served, whatever addresses `malloc` could give the earlier ones (non-null, 16-aligned, not live, the block below $2^{48}$).
--   - **Other hooks.** `Spec.keepsTrace S`: `S` with the trace unchanged on return, the form every non-allocator hook takes, so that only the allocator writes allocator events.
--
--   Grounding: POSIX `malloc()` “shall allocate unused space for an object whose size in bytes is specified by *size*”, `calloc()` “shall allocate unused space for an array of *nelem* elements each of whose size in bytes is *elsize*. The space shall be initialized to all bits 0.” and “shall fail if: [ENOMEM] Insufficient memory is available, including the case when *nelem* \* *elsize* would overflow.”; `free()` “shall cause the space pointed to by *ptr* to be deallocated”; the log is what a leak checker that wraps `malloc` and `free` records. A hook that meets `freeSpec` sees only $p$ but must log the block's bytes, so `live p n` must let the allocator recover $n$ (a real allocator behind a logging shim records the requested size). `errno` after a failure is only required to be nonzero: the `malloc()` rationale notes that “Some implementations set errno to [EAGAIN] to signal memory allocation failures that might succeed if retried and [ENOMEM] for failures that are unlikely to ever succeed”, which XSH 2.3 “permits”. `fits` is not constrained: an allocator that never has room meets every contract, so a client that wants allocation to succeed must assume `fits` facts (a mission's non-vacuity statement exhibits an allocator with room). `freeSpec` asks for the block's token, not for the address to be live in the log; a client's leak statement replays the log from the blocks it accounts for (`NetLog`), where a `free` of an address not in them fails the replay. Allocator contracts with a capacity over an event list are also used in Google DeepMind's verified musl `mallocng` (code-verification, `LibsignalBinary/Heap`).
--
--   First used by the mission [*BoringSSL's ChaCha20-Poly1305 AEAD API on AArch64 leaks no heap memory*](https://prove2.me/missions/BoringSSL%27s%20ChaCha20-Poly1305%20AEAD%20API%20on%20AArch64%20leaks%20no%20heap%20memory) (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)), whose contracts account for every block the library allocates and frees through this log.
-- source:
--   IEEE Std 1003.1-2024 (POSIX.1-2024), The Open Group Base Specifications Issue 8 (https://pubs.opengroup.org/onlinepubs/9799919799/), malloc(), calloc() and free() (System Interfaces volume), as hook contracts recording each allocation and each release in the execution trace, with a capacity predicate deciding when a request is served; the cExtern hook form is DeepMind's (Google DeepMind, code-verification (arm64-semantics), Apache License 2.0, commit 8c8d371f1962ac73435c8eb148678991f5c3470d); ours

import Definitions.hex_3c.hex_e2.Def_Libc_Malloc

/-!
# Contracts of `malloc`, `calloc` and `free` with an allocation log (allocator v2)

The second version of the C allocator contracts (bundle `Libc_Malloc` is the first). It adds three things that the
first version cannot state:

- **An allocation log.** Each successful `malloc` or `calloc` appends a `libc.malloc` event (address and size) to the
  execution trace (`State.trace`, `TraceEvent.userDefined`), and each `free` of a block appends a `libc.free` event
  carrying the block's address and the bytes it held when it was freed. This is the view of a leak checker that
  instruments `malloc` and `free`. The trace is part of the machine state, not ghost state, so a contract that states
  how a call extends the trace states exactly which blocks it allocates, which it frees, and what the freed blocks
  held. A function that leaks a block, or frees one without erasing a secret first, extends the trace differently.
- **A capacity.** The allocator has a predicate `fits L n`: after the allocation log `L`, a request for `n` bytes
  is served. When it holds, `malloc` and `calloc` return a block and do not end the process; when it fails, they may
  return `NULL` or end the process for lack of memory. The first version's "reliable" contracts could only be met
  by an allocator that ends the process instead of returning `NULL`; here reliability is a precondition about the
  log, which a real allocator can meet.
- **A pool indexed by the log.** The allocator's own state is `pool L` for the log `L` of the trace, so an
  allocator's bookkeeping (a bump pointer, free lists) can be tied to the allocations it has made.

The other hooks of a program must leave the trace alone (`Spec.keepsTrace`), so that only the allocator writes these
events.
-/

namespace Libc.AllocLog

open Arm64 ProofLib VerifiedLibraries.Musl

/-! ## Events -/

/-- The 8 little-endian bytes of `v`. -/
def le64 (v : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun i => v.extractLsb' (8 * i) 8

/-- The 64-bit value whose little-endian bytes are the first 8 of `bs` (missing bytes read as 0). -/
def ofLe64 (bs : List (BitVec 8)) : BitVec 64 :=
  BitVec.ofNat 64 (((bs.take 8).zipIdx).foldl (fun acc (b, i) => acc + b.toNat * 256 ^ i) 0)

/-- An allocator event: `malloc p n`, a block of `n` bytes at `p` handed out (by `malloc` or `calloc`);
`free p bs`, the block at `p` released while holding the bytes `bs`. -/
inductive AllocEv where
  | malloc (p : BitVec 64) (n : Nat)
  | free (p : BitVec 64) (bs : List (BitVec 8))
  deriving DecidableEq, Repr

/-- The trace tag of a `malloc` event. -/
def mallocTag : String := "libc.malloc"

/-- The trace tag of a `free` event. -/
def freeTag : String := "libc.free"

/-- The trace event recording `e`: tag `libc.malloc` with the address and the size as 8 little-endian bytes
each, or tag `libc.free` with the address followed by the freed bytes. -/
def AllocEv.toTrace : AllocEv → TraceEvent
  | .malloc p n => .userDefined mallocTag (le64 p ++ le64 (BitVec.ofNat 64 n))
  | .free p bs => .userDefined freeTag (le64 p ++ bs)

/-- The allocator event a trace event records, if any. -/
def AllocEv.ofTrace : TraceEvent → Option AllocEv
  | .userDefined t pl =>
      if t = mallocTag ∧ pl.length = 16 then some (.malloc (ofLe64 pl) (ofLe64 (pl.drop 8)).toNat)
      else if t = freeTag ∧ 8 ≤ pl.length then some (.free (ofLe64 pl) (pl.drop 8))
      else none
  | _ => none

/-- The allocation log of a trace: its allocator events, in order. -/
def allocLog (tr : List TraceEvent) : List AllocEv :=
  tr.filterMap AllocEv.ofTrace

/-- The live blocks after a log: `liveAfter L p = some n` when the last event at `p` is `malloc p n`. -/
def liveAfter (L : List AllocEv) : BitVec 64 → Option Nat :=
  L.foldl (fun live e => match e with
    | .malloc p n => fun q => if q = p then some n else live q
    | .free p _ => fun q => if q = p then none else live q) (fun _ => none)

/-! ## The allocator -/

/-- An allocator with a log. `pool L` is its own state after the log `L` (free lists, arenas, metadata), owned by
whoever calls it; `live p n` is the token of a live block of `n` bytes at `p` (without its contents); `fits L n`
says that after the log `L` a request for `n` bytes is served. -/
structure Allocator where
  pool : List AllocEv → SepProp
  live : BitVec 64 → Nat → SepProp
  noWrap : ∀ (p : BitVec 64) (n : Nat), live p n ⊢ ⌜p.toNat + n ≤ 2 ^ 64⌝ ∗ live p n
  fits : List AllocEv → Nat → Prop

/-- A block of `n = bs.length` bytes at `p` from `A`, holding `bs`: `p` is non-null and 16-aligned, and the token
and the bytes lie in the user address space. -/
def blockWith (A : Allocator) (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % mallocAlign = 0⌝ ∗ UserSpace.within (A.live p bs.length ∗ (p ↦ₛ bs))

/-- A block of `n` bytes at `p` from `A`, of unspecified content. -/
def block (A : Allocator) (p : BitVec 64) (n : Nat) : SepProp :=
  ∃∗ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ blockWith A p bs

/-! ## Contracts -/

/-- The contract of `malloc(n)` for the allocator `A`, with the calling thread's `errno` at `ea`; ghost
`(n, e, tr)`, `e` the value of `errno` and `tr` the trace on entry.

On success the result `p` is a fresh block (not live in the log), the trace gains `malloc p n`, and the pool
follows the log. `NULL` leaves the trace and the pool unchanged and sets `errno` to a nonzero value when `n ≠ 0`;
it is allowed only when `n = 0` or the request does not fit. Ending the process for lack of memory is allowed only
when the request does not fit. -/
def mallocSpec (A : Allocator) (ea : BitVec 64) : Spec (Nat × BitVec 32 × List TraceEvent) :=
  Spec.allowOomWhen (φ := fun (n, _, tr) _ _ => ¬ A.fits (allocLog tr) n) <| cExtern
    (fun (n, _, tr) s => (s.readReg64 .x0).toNat = n ∧ s.trace = tr)
    (fun (_, e, tr) => A.pool (allocLog tr) ∗ Glibc.errnoAt ea e)
    (fun (n, _, tr) sf =>
      let p := sf.readReg64 .x0
      if p = 0#64 then
        ⌜sf.trace = tr ∧ (n = 0 ∨ ¬ A.fits (allocLog tr) n)⌝ ∗ A.pool (allocLog tr) ∗
          ∃∗ e' : BitVec 32, ⌜n ≠ 0 → e' ≠ 0#32⌝ ∗ Glibc.errnoAt ea e'
      else
        ⌜sf.trace = tr ++ [(AllocEv.malloc p n).toTrace] ∧ liveAfter (allocLog tr) p = none⌝ ∗
          A.pool (allocLog tr ++ [.malloc p n]) ∗ block A p n ∗ errnoAny ea)

/-- The contract of `calloc(m, k)` for `A`, with `errno` at `ea`; ghost `(m, k, e, tr)`. As `malloc(m * k)` with
the bytes zero; `NULL` with a nonzero product sets `errno` to a nonzero value, `ENOMEM` for a product above
`2^64 - 1`. -/
def callocSpec (A : Allocator) (ea : BitVec 64) : Spec (Nat × Nat × BitVec 32 × List TraceEvent) :=
  Spec.allowOomWhen (φ := fun (m, k, _, tr) _ _ => ¬ A.fits (allocLog tr) (m * k)) <| cExtern
    (fun (m, k, _, tr) s =>
      (s.readReg64 .x0).toNat = m ∧ (s.readReg64 .x1).toNat = k ∧ s.trace = tr)
    (fun (_, _, e, tr) => A.pool (allocLog tr) ∗ Glibc.errnoAt ea e)
    (fun (m, k, _, tr) sf =>
      let p := sf.readReg64 .x0
      if p = 0#64 then
        ⌜sf.trace = tr ∧ (m * k = 0 ∨ 2 ^ 64 ≤ m * k ∨ ¬ A.fits (allocLog tr) (m * k))⌝ ∗
          A.pool (allocLog tr) ∗
          ∃∗ e' : BitVec 32, ⌜(m * k ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ m * k → e' = ENOMEM)⌝ ∗
            Glibc.errnoAt ea e'
      else
        ⌜m * k < 2 ^ 64 ∧ sf.trace = tr ++ [(AllocEv.malloc p (m * k)).toTrace] ∧
          liveAfter (allocLog tr) p = none⌝ ∗
          A.pool (allocLog tr ++ [.malloc p (m * k)]) ∗
          blockWith A p (List.replicate (m * k) 0#8) ∗ errnoAny ea)

/-- The contract of `free(p)` for `A`; ghost `(p, bs, tr)`: `p = 0` (then `bs` is irrelevant) leaves everything
unchanged; otherwise `p` is a live block holding `bs`, which is consumed, and the trace gains `free p bs`. `free`
never fails and does not change `errno`. -/
def freeSpec (A : Allocator) : Spec (BitVec 64 × List (BitVec 8) × List TraceEvent) :=
  cExtern
    (fun (p, _, tr) s => s.readReg64 .x0 = p ∧ s.trace = tr)
    (fun (p, bs, tr) => A.pool (allocLog tr) ∗
      (if p = 0#64 then emp else A.live p bs.length ∗ (p ↦ₛ bs)))
    (fun (p, bs, tr) sf =>
      if p = 0#64 then ⌜sf.trace = tr⌝ ∗ A.pool (allocLog tr)
      else ⌜sf.trace = tr ++ [(AllocEv.free p bs).toTrace]⌝ ∗ A.pool (allocLog tr ++ [.free p bs]))

/-! ## Leak accounting

The vocabulary in which a client states what a call allocates and frees: the net effect of the events it
logs, replayed from the blocks that were live before. -/

/-- A list of blocks, each an address and a size. -/
abbrev Blocks : Type := List (BitVec 64 × Nat)

/-- The size of the block at `p` in `B`, if `B` has one there (the first, if several). -/
def Blocks.sizeAt (B : Blocks) (p : BitVec 64) : Option Nat :=
  (B.find? fun b => b.1 = p).map Prod.snd

/-- Replaying the events `L` from the live blocks `live` (address to size) ends with the live blocks
`out`: each `malloc p n` is at an address `p` not live at that point and makes it live with `n` bytes;
each `free p bs` is at a live address whose block has `bs.length` bytes, and ends it. -/
def Replays : (BitVec 64 → Option Nat) → List AllocEv → (BitVec 64 → Option Nat) → Prop
  | live, [], out => out = live
  | live, .malloc p n :: L, out =>
      live p = none ∧ Replays (fun q => if q = p then some n else live q) L out
  | live, .free p bs :: L, out =>
      live p = some bs.length ∧ Replays (fun q => if q = p then none else live q) L out

/-- The events `L`, replayed from exactly the blocks `B`, leave exactly the blocks `B'` (`Replays`); in
each of `B` and `B'` no address occurs twice. Blocks allocated and freed within `L` may come and go;
a block allocated in `L` and not freed must be in `B'`, and a block of `B` that `L` does not free must
be in `B'` too. -/
def NetLog (B : Blocks) (L : List AllocEv) (B' : Blocks) : Prop :=
  (B.map Prod.fst).Nodup ∧ (B'.map Prod.fst).Nodup ∧ Replays B.sizeAt L B'.sizeAt

/-- Each `malloc` of `L` is at an address not live after the log `L0` followed by the events of `L`
before it: the freshness `mallocSpec` and `callocSpec` promise, for a stretch `L` of the log after `L0`. -/
def FreshAfter (L0 L : List AllocEv) : Prop :=
  ∀ (i : Nat) (p : BitVec 64) (n : Nat), L[i]? = some (.malloc p n) → liveAfter (L0 ++ L.take i) p = none

/-- From the state `s0` to the state `sf` the trace has grown by allocator events `L` only, each
allocation of fewer than `2^64` bytes (the size its trace event records) and fresh in the whole log
(`FreshAfter`), and these, replayed from the blocks `B`, leave the blocks `B'` (`NetLog`). -/
def LogsNet (s0 sf : State) (B B' : Blocks) : Prop :=
  ∃ L : List AllocEv, sf.trace = s0.trace ++ L.map AllocEv.toTrace ∧
    (∀ (p : BitVec 64) (n : Nat), AllocEv.malloc p n ∈ L → n < 2 ^ 64) ∧ FreshAfter (allocLog s0.trace) L ∧
    NetLog B L B'

/-- After the log `L`, requests for the sizes `ns`, made one after another, are all served (`fits`),
whatever addresses `malloc` could give the earlier ones (non-null, 16-aligned, not live, the block below
`2^48`). -/
def FitsSeq (A : Allocator) : List AllocEv → List Nat → Prop
  | _, [] => True
  | L, n :: ns => A.fits L n ∧ ∀ p : BitVec 64, p ≠ 0#64 → p.toNat % mallocAlign = 0 →
      p.toNat + n ≤ 2 ^ 48 → liveAfter L p = none → FitsSeq A (L ++ [.malloc p n]) ns

/-- `S`, also leaving the trace unchanged on a normal return: the form every hook other than the allocator's
takes, so that only the allocator writes allocator events. -/
def _root_.Arm64.Spec.keepsTrace {α : Type} (S : Spec α) : Spec α :=
  { S with post := fun x s0 sf => ⌜sf.trace = s0.trace⌝ ∗ S.post x s0 sf }

end Libc.AllocLog



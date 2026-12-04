-- Prove2me | Definitions.hex_3c.hex_e2.Def_Libc_Malloc
-- name    : Libc_Malloc
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T00:43:47.953611+00:00
-- url     : https://prove2.me/theorems/3ce2a4fe-3e08-5593-8958-b37d8412d5e9
-- title:
--   Contracts of malloc, calloc, free and __errno_location
-- statement:
--   Hook contracts, in the form of DeepMind's external C contracts (`cExtern`: arguments in `x0`, `x1`, the result in `x0`, 4096 bytes of stack below the caller's stack pointer for the callee), for the C allocator and the `errno` accessor as C17 (7.22.3) and POSIX.1-2024 document them. A conforming C library meets them if its heap lies below $2^{48}$ and its pointers carry no tag in the top byte: the contracts ask every block to lie below $2^{48}$ (`UserSpace.within`, the user address space of AArch64 Linux with 48-bit addresses), so an allocator handing out tagged pointers (memory tagging, a top-byte-ignore heap) is not covered. The allocator is the semantics' abstract `Arm64.Allocator`: `A.pool` is its own state, owned by the caller of an allocating function, and `A.live p n` the token of a live block of $n$ bytes at $p$.
--   - `mallocSpec A ea`: `malloc(n)` returns a block — a nonzero address $p$, aligned to 16 (`mallocAlign`, `_Alignof(max_align_t)` on AArch64 Linux), with the token and $n$ writable bytes of unspecified content, all below $2^{48}$ (`UserSpace.within`) — or `NULL`, setting `errno` to a nonzero error number when $n \neq 0$ (`ENOMEM`, or `EAGAIN`, which POSIX's rationale also allows; for $n = 0$ a null return may leave any value in `errno`). On success `errno` is unspecified.
--   - `callocSpec A ea`: `calloc(m, k)` is `malloc(m * k)` with the bytes zero; a null return sets a nonzero error number, and `ENOMEM` when the product exceeds `SIZE_MAX`.
--   - `freeSpec A`: `free(NULL)` does nothing; otherwise the argument is a live block of `A`, which the call consumes (token and bytes); `errno` is unchanged.
--   - `errnoLocationSpec ea`: `__errno_location()` returns `ea` and changes nothing; `errnoAny ea` is the calling thread's `errno` cell holding some value.
--   - `malloc` and `calloc` may also end the process for lack of memory (`.OutOfMemory`), as the semantics' kernel does when `mmap` or `brk` exceeds the physical memory available; the contracts of `free` and `__errno_location` do not admit it.
--   - `mallocNoFailSpec A ea`, `callocNoFailSpec A ea`: the contracts of a reliable allocator, `mallocSpec` (`callocSpec`) with, in addition, a non-`NULL` result whenever $n \neq 0$ (for `calloc`, whenever $m \cdot k \neq 0$ and $m \cdot k < 2^{64}$); the process may still end for lack of memory. No C library promises this; a hook meeting it is the hypothesis under which a caller's allocation-failure branches are unreachable.
--
--   POSIX.1-2024's defining sentences: `malloc`, “The malloc() function shall allocate unused space for an object whose size in bytes is specified by size and whose value is unspecified.”, “The pointer returned if the allocation succeeds shall be suitably aligned so that it may be assigned to a pointer to any type of object with a fundamental alignment requirement and then used to access such an object in the space allocated (until the space is explicitly freed or reallocated).”, “If the size of the space requested is 0, the behavior is implementation-defined: either a null pointer shall be returned, or the behavior shall be as if the size were some non-zero value, except that the behavior is undefined if the returned pointer is used to access an object.”, “Upon successful completion, malloc() shall return a pointer to the allocated space; if size is 0, the application shall ensure that the pointer is not used to access an object. Otherwise, it shall return a null pointer [CX] and set errno to indicate the error.”; `calloc`, “The calloc() function shall allocate unused space for an array of nelem elements each of whose size in bytes is elsize. The space shall be initialized to all bits 0.”, “The calloc() function shall fail if: [ENOMEM] [CX] Insufficient memory is available, including the case when nelem * elsize would overflow.”; `free`, “The free() function shall cause the space pointed to by ptr to be deallocated; that is, made available for further allocation. If ptr is a null pointer, no action shall occur. Otherwise, if the argument does not match a pointer earlier returned by aligned_alloc(), calloc(), malloc(), [ADV] posix_memalign(), realloc(), [CX] reallocarray(), or a function in POSIX.1-2024 that allocates memory as if by malloc(), or if the space has been deallocated by a call to free(), [CX] reallocarray(), or realloc(), the behavior is undefined.”, “[CX] The free() function shall not modify errno if ptr is a null pointer or a pointer previously returned as if by malloc() and not yet deallocated.”; `errno`, “The lvalue to which the macro errno expands is used by many functions to return error values.” The contracts read `errno` as the 4-byte cell at the address `__errno_location()` returns, as glibc and musl implement the macro.
--
--   `ENOMEM` is the Linux value 12, defined in this bundle. The contracts were checked against musl 1.2.5 and glibc 2.41 by a C test of each concrete claim (repository `dbenbenn/arm64-semantics-p2m`, `LibcTests/pthread_malloc`).
-- source:
--   IEEE Std 1003.1-2024 (POSIX.1-2024), The Open Group Base Specifications Issue 8 (https://pubs.opengroup.org/onlinepubs/9799919799/), malloc, calloc, free (and ISO C17 7.22.3) and errno (__errno_location), as hook contracts

import Definitions.hex_46.hex_00.Def_Glibc_Base
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr

/-!
# Contracts of `malloc`, `calloc`, `free` and `__errno_location`

Contracts for the C allocator and the `errno` accessor, in the form of DeepMind's external C hook
contracts (`cExtern`): arguments in `x0`, `x1`, the result in `x0`, and `externStack` bytes of
stack below the caller's stack pointer for the callee. They state what C17 (7.22.3) and POSIX.1-2024
document, so that any conforming C library meets them; musl 1.2.5 and glibc 2.41 both do.

The allocator is the abstract `Arm64.Allocator` of the semantics' library: `A.pool` is the
allocator's own state (free lists, arenas, metadata), owned by whoever calls the allocator, and
`A.live p n` is the token of a live block of `n` bytes at `p`. A contract quantifies over the
allocator, so it holds for every implementation, and because the pool is owned it is out of reach
of any frame: memory the allocator hands out is memory no caller held.

- `malloc(n)` either returns a block or returns `NULL` (`0`). A block is a non-null address `p`,
  aligned to 16 (`_Alignof(max_align_t)` on AArch64 Linux), with the token `A.live p n` and `n`
  writable bytes of unspecified content; the token and the bytes lie in the user address space
  (`UserSpace.within`). `NULL` with `n ≠ 0` sets `errno` to a nonzero error number (POSIX: "set
  errno to indicate the error", `ENOMEM`, or `EAGAIN` as its rationale allows); for `n = 0` a null
  return may set `errno` to any value. On success `errno` is unspecified (C17 7.5p3).
- `calloc(m, k)` is `malloc(m * k)` with the bytes zero, and `NULL` with `ENOMEM` when `m * k`
  exceeds `SIZE_MAX` (C17 7.22.3.2: the space for an array; POSIX: `ENOMEM`).
- `free(p)`: `NULL` does nothing; otherwise `p` must be a live block of the same allocator, which
  the call consumes (token and bytes). `free` does not change `errno` (POSIX.1-2024).
- The allocating calls may end the process for lack of memory (`.OutOfMemory`): the semantics' kernel
  does that when `mmap` or `brk` exceeds `State.physMemAvail`, as Linux's OOM killer does.
- `__errno_location()` returns the address `ea` of the calling thread's `errno` and changes nothing.
- A reliable allocator (`mallocNoFailSpec`, `callocNoFailSpec`): one whose `malloc` and `calloc` never
  return `NULL` for a nonzero size that fits in `size_t` (they may still end the process for lack of
  memory). No C library promises this; a hook meeting it together with `mallocSpec` (`callocSpec`)
  is the hypothesis under which a caller's allocation-failure branches are unreachable.

`errno` is the four bytes at `ea` (`Glibc.errnoAt`); a contract that may write it owns them.
-/

namespace Libc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- `ENOMEM`, "Out of memory" (Linux, `asm-generic/errno-base.h`). -/
def ENOMEM : BitVec 32 := 12#32

/-- The alignment of every block `malloc` and `calloc` return: `_Alignof(max_align_t)`, 16 on
AArch64 Linux. -/
def mallocAlign : Nat := 16

/-- A block of `n` bytes at `p` from the allocator `A`, holding `bs` (`bs.length = n`): `p` is
non-null and 16-aligned, and the block's token and bytes lie in the user address space. -/
def blockWith (A : Arm64.Allocator) (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % mallocAlign = 0⌝ ∗ UserSpace.within (A.live p bs.length ∗ (p ↦ₛ bs))

/-- A block of `n` bytes at `p` from `A`, of unspecified content. -/
def block (A : Arm64.Allocator) (p : BitVec 64) (n : Nat) : SepProp :=
  ∃∗ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ blockWith A p bs

/-- `errno` after a call that leaves it unspecified: some value. -/
def errnoAny (ea : BitVec 64) : SepProp :=
  ∃∗ e : BitVec 32, Glibc.errnoAt ea e

/-- The contract of `malloc(n)` for the allocator `A`, with the calling thread's `errno` at `ea`;
ghost `(n, e)`, `e` the value of `errno` on entry. -/
def mallocSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (Nat × BitVec 32) :=
  Spec.allowOom <| cExtern
    (fun (n, _) s => (s.readReg64 .x0).toNat = n)
    (fun (_, e) => A.pool ∗ Glibc.errnoAt ea e)
    (fun (n, _) sf =>
      let p := sf.readReg64 .x0
      A.pool ∗
        (if p = 0#64 then
          ∃∗ e' : BitVec 32, ⌜n ≠ 0 → e' ≠ 0#32⌝ ∗ Glibc.errnoAt ea e'
        else block A p n ∗ errnoAny ea))

/-- The contract of `calloc(m, k)` for the allocator `A`, with `errno` at `ea`; ghost `(m, k, e)`.
A product above `2^64 - 1` gives `NULL` with `ENOMEM`; otherwise as `malloc(m * k)`, the bytes
zero. -/
def callocSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (Nat × Nat × BitVec 32) :=
  Spec.allowOom <| cExtern
    (fun (m, k, _) s => (s.readReg64 .x0).toNat = m ∧ (s.readReg64 .x1).toNat = k)
    (fun (_, _, e) => A.pool ∗ Glibc.errnoAt ea e)
    (fun (m, k, _) sf =>
      let p := sf.readReg64 .x0
      A.pool ∗
        (if p = 0#64 then
          ∃∗ e' : BitVec 32, ⌜(m * k ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ m * k → e' = ENOMEM)⌝ ∗
            Glibc.errnoAt ea e'
        else ⌜m * k < 2 ^ 64⌝ ∗ blockWith A p (List.replicate (m * k) 0#8) ∗ errnoAny ea))

/-- `mallocSpec` for a reliable allocator: a nonzero size never gives `NULL`. -/
def mallocNoFailSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (Nat × BitVec 32) :=
  let s := mallocSpec A ea
  { s with post := fun g s0 sf => ⌜g.1 ≠ 0 → sf.readReg64 .x0 ≠ 0#64⌝ ∗ s.post g s0 sf }

/-- `callocSpec` for a reliable allocator: a nonzero product below `2^64` never gives `NULL`. -/
def callocNoFailSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (Nat × Nat × BitVec 32) :=
  let s := callocSpec A ea
  { s with post := fun g s0 sf =>
      ⌜g.1 * g.2.1 ≠ 0 → g.1 * g.2.1 < 2 ^ 64 → sf.readReg64 .x0 ≠ 0#64⌝ ∗ s.post g s0 sf }

/-- The contract of `free(p)` for the allocator `A`; ghost `(p, n)`: `p = 0` (and then `n` is
irrelevant), or `p` a live block of `n` bytes, consumed. -/
def freeSpec (A : Arm64.Allocator) : Spec (BitVec 64 × Nat) :=
  cExtern
    (fun (p, _) s => s.readReg64 .x0 = p)
    (fun (p, n) => A.pool ∗ (if p = 0#64 then emp else A.live p n ∗ memRegion p n))
    (fun _ _ => A.pool)

/-- The contract of `__errno_location()`: returns `ea`, the address of the calling thread's
`errno`, and changes no memory. -/
def errnoLocationSpec (ea : BitVec 64) : Spec Unit :=
  cExtern (fun _ _ => True) (fun _ => emp) (fun _ sf => ⌜sf.readReg64 .x0 = ea⌝)

end Libc



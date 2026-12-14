-- Prove2me | Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
-- name    : ChachaPolyCt_Heap
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:22:39.35441+00:00
-- url     : https://prove2.me/theorems/b8ab18d1-647c-55e9-b8ef-f2c95c70cbb2
-- title:
--   musl's allocator as a constant-time family of calls (HeapOk)
-- statement:
--   `HeapOk prog Inv` says that `Inv` represents musl 1.2.5's `mallocng` heap in the executable and that `malloc`, `calloc`, `realloc` and `free` meet constant-time contracts (`CtCall`, bundle `ChachaPolyCt_Calls`) over it. `Inv env L R b n t s` reads: in state `s`, the live blocks are `L` (user pointer and requested size), every request is at most `R` bytes, and the credits `b` (physical memory), `n` and `t` (address-space mappings and bytes) remain.
--   - **Memory.** (`IsRw`, `IsReadable`, `InRange` and `InImage` are in bundle `ChachaPolyCt_Calls`.) `HeapEnv.others` is the memory other code owns; it lies off the image (a field of the structure), so the image's statics are never `others`: the allocator writes only its own (`HeapStatic`) and `errno`. `FreshBlock`: a nonempty, 16-byte aligned block below $2^{48}$, mapped read-write, disjoint from the live blocks, from `others` (the memory `HeapEnv.others` that other code owns) and from the executable's static image `InImage`, `[0x1000000, 0x1012000)` (code, GOT, `.data`, `.bss`): `mallocng` serves blocks from `mmap`, never from the image.
--   - **Start and frame.** `HeapInit` is the state `__init_libc` leaves (allocator statics zero, `libc` fields, `auxv` with its `AT_RANDOM` seed, `errno`, the image mapped, the program break at its start, at or above the image's end); `HeapEnvOk` says `others` is mapped and apart from the `auxv` vector and the `AT_RANDOM` seed. `HeapFrame`: other code may change bytes of live blocks, of `others`, and of the image's statics other than `HeapStatic` and `FrozenStatic`, and nothing else.
--   - **Budgets.** Per live block, `mallocPhysCost` (a slotted block pins at most one group, under 1 MiB + a page; a mapped block its mapping), `mapCountCost`, `mapByteCost`; `init` sets aside `heapInitReserve` and `vaReserveBytes` of physical memory and `vaReserveCount`/`vaReserveBytes` of address space for what `mallocng` keeps beyond its live blocks; `MappedWithin m I T` (the mapped memory below $2^{48}$ lies in `I` intervals of total length `T`) and `HeapVaFits`, a pigeonhole bound under which a gap for every mapping exists; credits are refunded on `free`.
--   - **Live blocks.** The `live` clause: live blocks end below $2^{48}$, are pairwise disjoint, disjoint from `others` and from the image, and stay mapped read-write.
--   - **Contracts.** Each call's precondition `HeapCallPre` asks the representation, the caller's secrets inside live blocks or `others`, the argument registers and return address public, and `heapStackNeed` bytes of stack (`StackOk`) in `others`; its post gives the new live list (a fresh block for `malloc`/`calloc`/`realloc`, zeroed for `calloc`), the credits spent or refunded, and changes only the allocator's own memory (off the image, neither a live block nor `others`; in the image, `HeapStatic`), the stack below the entry `sp`, `errno` and the bytes `extra` (the block being freed), and keeps the permissions of `others` and of every live block except the block `freed`. The secrets after a call are the caller's, with the caller-saved registers except `x0` and the stack below the entry `sp`, where `mallocng` saves callee-saved registers that may hold the caller's secrets (`heapSecOut`).
--
--   The contents of free memory are public: the contracts compare two runs only when they agree outside live blocks and `others`. In musl's allocator a reused block's stale bytes steer `malloc` (`enframe` reads stale header bytes of the old slot), so a caller that frees secret data with plain `free` breaks this precondition; BoringSSL's `OPENSSL_free` zeroes first (bundle `ChachaPolyCt_Ossl`).
--
--   **Repaired 2026-12-14.** `HeapEnvOk` keeps the auxv vector and the AT_RANDOM seed off `others` only, so they may lie in writable image memory, which `HeapFrame` lets other code rewrite; the first allocation then faults, and no representation meets `HeapOk` ([`exists_heapOk`](https://prove2.me/theorems/f027d288-c762-5c28-b325-5a0f89310008) is disproved). The mission now uses bundle [`ChachaPolyCt_Heap_v2`](https://prove2.me/theorems/111a6f17-1261-53d1-b9ea-3ba491985355): `HeapEnvOk_v2` adds that the vector, up to its `AT_NULL` entry, and every seed lie off the image, and `HeapOk_v2` is `HeapOk` with `init` asking for it (milestone M1 is [`exists_heapOk_v2`](https://prove2.me/theorems/7ad53785-b6ce-5c90-9b31-a96bcbb72513)).
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/malloc/mallocng (malloc, calloc, realloc, free)

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

/-!
# The allocator family: musl 1.2.5 `mallocng` in the driver, as relational contracts

`HeapOk prog Inv` says that `Inv` represents the allocator's state and that `malloc`, `calloc`,
`realloc` and `free` of the driver ELF meet constant-time contracts (`CtCall`) over it. Milestone M1
states `∀ k, KernelOk k → ∃ Inv, HeapOk (kernelProgram k) Inv`: whoever proves it chooses the
representation.

`Inv env L R b n t s` reads: in state `s`, the allocator holds the live blocks `L` (user pointer and
requested size, in allocation order), it may still serve requests up to `R` bytes, and it has
physical-memory credit `b` and virtual-address credits `n` (mappings) and `t` (bytes). The
environment `env` is the memory other code owns (`HeapEnv`).

Budgets (ours). Upstream's proved `mallocng` interface (arm64-semantics v0.80.0,
`VerifiedLibraries/Mallocng/Proofs/Pure/Model.lean`) refunds no physical memory for a slotted
block and no VA slot at all, and stops at 20 GiB requests, while the driver allows fields up to
2^40 bytes and scripts of any length. Here every request spends physical, mapping and byte credits
(`mallocPhysCost`, `mapCountCost`, `mapByteCost`), and releasing the block (`free`, or `realloc`
of it) refunds them, so the credits in use are those of the live blocks. A call may consume more
than its own cost, since costs are amortized, but never more than the credit. Physical memory in
upstream's model is consumed only by writable mappings, so a live block's physical cost is the
mapping it can keep from being unmapped. What `mallocng` keeps mapped beyond its live blocks (at most
one empty group per size class, each under 1 MiB + a page, and `meta` areas, which are never
unmapped and grow with the most groups ever in use) is paid by a reserve that `init` sets aside
(`vaReserveCount`, `vaReserveBytes`, the latter in physical memory too, the latter in proportion to the credits, which bound the live
blocks at any time). The init clause hands out credits only when a pigeonhole bound holds
(`HeapVaFits`): the address space below 2^48 minus everything mapped at the start, the credits and
the reserve still leaves, between at most `I + n + reserve + 1` gaps, one gap as large as any single
mapping the allocator makes (`maxMapBytes`). Under a deterministic kernel that may place a mapping
in any free range, this is what rules out the model's `.OutOfMemory` for a non-fixed `mmap` with no
gap. The constants are ours and generous; they bound what `mallocng` maps, not what it needs.

Secrets. A call's secret memory lies in live user bytes or in `env.others`, never in a block being
freed or reallocated. Measured on 45 secret-variant pairs of the battery (`checks/lowdiff/
check_heap.py`): every byte that differs at an allocator call boundary is in a live user range or on
the stack, and no released block holds a secret. `mallocng` branches on stale bytes of reused memory
(`enframe` reads `p[-3]`, `p[-2]`), which is why released blocks must not be secret; BoringSSL's
`OPENSSL_free` wipes them first.
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses in the driver ELF (`nm` of `driver/script.elf`, sha256 7c9203fa…50db2) -/

/-- `malloc` (a branch to `__libc_malloc_impl`). -/
def mallocAddr : BitVec 64 := 0x100b31c#64
/-- `calloc`. -/
def callocAddr : BitVec 64 := 0x100b238#64
/-- `realloc` (a branch to `__libc_realloc`). -/
def reallocAddr : BitVec 64 := 0x100cd20#64
/-- `free` (a branch to `__libc_free`). -/
def freeAddr : BitVec 64 := 0x100b318#64

/-- `__malloc_context` (928 bytes in `.bss`). -/
def mallocCtxAddr : BitVec 64 := 0x1011218#64
/-- `__malloc_lock` (4 bytes in `.bss`). -/
def mallocLockAddr : BitVec 64 := 0x1011000#64
/-- `__malloc_replaced` (4 bytes in `.bss`). -/
def mallocReplacedAddr : BitVec 64 := 0x1011004#64
/-- The allocator's static data: `__malloc_context`, `__malloc_lock`, `__malloc_replaced`. -/
def HeapStatic (a : BitVec 64) : Prop :=
  InRange mallocCtxAddr 0x3a0 a ∨ InRange mallocLockAddr 4 a ∨ InRange mallocReplacedAddr 4 a

/-- The `n`-byte little-endian number at `a`. -/
def readLe (m : Memory) (a : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => (m.read8 a).toNat + 256 * readLe m (a + 1#64) n

/-! ## Live blocks -/

/-- Live blocks: user pointer and requested size. -/
abbrev Live := List (BitVec 64 × Nat)

/-- `a` is a user byte of a live block. -/
def InLive (L : Live) (a : BitVec 64) : Prop :=
  ∃ e ∈ L, InRange e.1 e.2 a

/-- A fresh block `[p, p + n)`: nonempty, 16-byte aligned, below 2^48, every byte mapped read-write, and
disjoint from the live blocks `L`, from the memory `others` owned by other code and from the
executable's static image. -/
def FreshBlock (others : BitVec 64 → Prop) (L : Live) (m : Memory) (p : BitVec 64) (n : Nat) :
    Prop :=
  p ≠ 0#64 ∧ 0 < n ∧ p.toNat % 16 = 0 ∧ p.toNat + n ≤ 2 ^ 48 ∧
  ∀ a, InRange p n a → IsRw m a ∧ ¬ InLive L a ∧ ¬ others a ∧ ¬ InImage a

/-! ## Budgets -/

/-- `mallocng`'s threshold for an individually mapped block (`MMAP_THRESHOLD`, 131052 bytes). -/
def mmapThreshold : Nat := 131052

/-- Mappings a live block of `req` bytes may keep, amortized (ours): each live block keeps at most
one top-level mapping (its group's, or its own) from being unmapped. -/
def mapCountCost (_req : Nat) : Nat := 2

/-- Mapped bytes (of any protection) a request of `req` bytes may add, amortized (ours). -/
def mapByteCost (req : Nat) : Nat :=
  if req < mmapThreshold then 2 ^ 22 else Arm64.pageAlignUp (req + 20) + 2 ^ 22

/-- Physical bytes a live block of `req` bytes may hold (ours): a slotted block pins at most one
top-level group, under 1 MiB + a page (upstream's cap `1081344`); an individually mapped block its
own mapping (upstream's `Pure.mallocPhysCost` for it). -/
def mallocPhysCost (req : Nat) : Nat :=
  if req < mmapThreshold then 1081344 else Arm64.pageAlignUp (req + 20) + 16384

/-- Physical bytes releasing a block of `req` bytes refunds: all of its cost. -/
def freePhysRefund (req : Nat) : Nat := mallocPhysCost req

/-- An upper bound on the length of any single mapping the allocator makes while it serves
requests of at most `R` bytes with at most `n` mapping credits: an individually mapped block (or
its `mremap` growth), a group (under 1 MiB + a page), or a reservation of `meta` areas (each
doubles the last, so it stays below twice the `meta` bytes ever needed: at most 48 nested groups
per live block plus 48 retained, about 40 bytes each, and at most `n / 2` live blocks). -/
def maxMapBytes (R n : Nat) : Nat :=
  max (Arm64.pageAlignUp (R + 20) + 2 ^ 16) (2 ^ 12 * (n + 2) + 2 ^ 21)

/-- The mapped bytes of `m` below 2^48 lie in at most `I` intervals of total length at most `T`. -/
def MappedWithin (m : Memory) (I T : Nat) : Prop :=
  ∃ ivs : List (Nat × Nat), ivs.length ≤ I ∧ (ivs.map Prod.snd).sum ≤ T ∧
    ∀ a : BitVec 64, a.toNat < 2 ^ 48 → (m.perm a).isSome →
      ∃ iv ∈ ivs, iv.1 ≤ a.toNat ∧ a.toNat < iv.1 + iv.2

/-- The pigeonhole bound: with `I` intervals and `T` bytes mapped at the start, and at most `n`
more mappings of `t` more bytes, the free space in `[2^16, 2^48)` exceeds `I + n + 1` times the
largest single mapping, so a gap for it always exists. -/
def VaFits (R n t I T : Nat) : Prop :=
  2 ^ 16 + T + t + (I + n + 1) * maxMapBytes R n ≤ 2 ^ 48

/-- Mappings the allocator may keep beyond its live blocks' credits (ours): one retained empty
group per size class (48), `meta` area reservations (each doubles the last, so fewer than 40 below
2^48), the program-break area and its guard page. -/
def vaReserveCount : Nat := 96

/-- Mapped bytes the allocator may keep beyond its live blocks' credits, with `n` mapping credits
in all (ours): 48 retained groups of at most 1 MiB + a page (`mallocng` keeps a group's slots
below 2^16 units of 16 bytes), the program-break area, and `meta` areas (all reservations
together at most twice the largest, see `maxMapBytes`). -/
def vaReserveBytes (n : Nat) : Nat := 2 ^ 27 + 2 ^ 13 * n

/-- The pigeonhole bound with the reserve: `n` mapping and `t` byte credits, plus the reserve. -/
def HeapVaFits (R n t I T : Nat) : Prop :=
  VaFits R (n + vaReserveCount) (t + vaReserveBytes n) I T

/-- Physical memory the allocator may use before its first request beyond any credit (ours). -/
def heapInitReserve : Nat := 2 ^ 24

/-- Stack bytes below `sp` any allocator call may use (ours; upstream's v0.80.0 needs are at most
4960). -/
def heapStackNeed : Nat := 8192

/-! ## The environment and the start state -/

/-- What the allocator shares with other code: `others`, the memory outside the executable's
image that other code owns (its stacks, `argv`, the blocks of a C library other than this
allocator). Other code may write it at any time and may keep secrets in it; the allocator never
reads it (except as a caller's argument), and never maps or writes it. The image's static data is
not in `others`: each static region is named by the code that owns it, and the allocator writes only
its own (`HeapStatic`) and `errno`. -/
structure HeapEnv where
  others : BitVec 64 → Prop
  /-- `others` lies off the executable's image. -/
  others_offImage : ∀ a, others a → ¬ InImage a

/-- The allocator's start state, as `__init_libc` leaves it before `main`: its static data is
zero and writable; `libc.need_locks = 0`, `libc.page_size = 4096`, and `libc.auxv` points to a
readable `auxv` vector, terminated by `AT_NULL`, that names an `AT_RANDOM` seed, every
`AT_RANDOM` entry naming 16 readable bytes (the allocator reads every one);
the shared environment holds (`EnvOk`: the thread pointer fixed, so `errno` is a fixed `.bss`
word, writable); the executable's static image is mapped; and the program break is at its start,
at or above the image's end. -/
def HeapInit (s : State) : Prop :=
  s.status = .Running ∧ EnvOk s ∧
  (∀ a, HeapStatic a → IsRw s.mem a ∧ s.mem.read8 a = 0#8) ∧
  s.mem.read8 (libcAddr + 3#64) = 0#8 ∧
  readLe s.mem (libcAddr + 48#64) 8 = 4096 ∧
  (∃ (auxv : BitVec 64) (pairs : List (Nat × Nat)),
    readLe s.mem (libcAddr + 8#64) 8 = auxv.toNat ∧
    (pairs ++ [(0, 0)]).length * 16 + auxv.toNat ≤ 2 ^ 48 ∧
    (∀ (i : Nat) (h : i < pairs.length),
      readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 = (pairs[i]'h).1 ∧
      readLe s.mem (auxv + BitVec.ofNat 64 (16 * i + 8)) 8 = (pairs[i]'h).2 ∧
      (pairs[i]'h).1 ≠ 0) ∧
    readLe s.mem (auxv + BitVec.ofNat 64 (16 * pairs.length)) 8 = 0 ∧
    (∀ j < 16 * (pairs.length + 1), IsReadable s.mem (auxv + BitVec.ofNat 64 j)) ∧
    (∃ rnd, (25, rnd) ∈ pairs) ∧
    ∀ rnd, (25, rnd) ∈ pairs →
      rnd + 16 ≤ 2 ^ 48 ∧ ∀ j < 16, IsReadable s.mem (BitVec.ofNat 64 (rnd + j))) ∧
  (∀ a, InImage a → (s.mem.perm a).isSome) ∧
  s.os.brk = s.os.brkStart ∧ 0x1012000 ≤ s.os.brkStart.toNat

/-- The environment fits the start state `s`: the memory other code owns is mapped at the start,
and is disjoint from the `auxv` vector and from the `AT_RANDOM` seed (which the allocator
reads). -/
def HeapEnvOk (env : HeapEnv) (s : State) : Prop :=
  (∀ a, env.others a → (s.mem.perm a).isSome) ∧
  ∀ (auxv : BitVec 64) (k : Nat) (rnd : Nat),
    readLe s.mem (libcAddr + 8#64) 8 = auxv.toNat →
    (∀ i < k, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
    (∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a) ∧
    (readLe s.mem (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
      readLe s.mem (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd →
      ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a)

/-! ## Calls -/

/-- What other code may do between allocator calls without disturbing the allocator: change
bytes of live blocks, of `others`, and of the image's static data other than the allocator's own
(`HeapStatic`) and `FrozenStatic`, and nothing else (no mapping, permission, VM metadata, program
break, physical budget or thread pointer changes). -/
def HeapFrame (env : HeapEnv) (L : Live) (s s' : State) : Prop :=
  (∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) ∧
  (∀ a, ¬ InLive L a → ¬ env.others a → (¬ InImage a ∨ HeapStatic a ∨ FrozenStatic a) →
    s'.mem.read8 a = s.mem.read8 a) ∧
  s'.os.brk = s.os.brk ∧ s'.os.brkStart = s.os.brkStart ∧
  s'.physMemAvail = s.physMemAvail ∧ s'.tpidrEl0 = s.tpidrEl0

/-- The public parameter of an allocator call: the caller's secrets, the allocator's
representation indices, the request, and the lowest stack address the call may use. -/
structure HeapArgs where
  sec : Secrets
  L : Live
  R : Nat
  b : Nat
  n : Nat
  t : Nat
  /-- The request: `malloc`'s size, `calloc`'s two factors (`req2`), `realloc`'s new size. -/
  req : Nat
  req2 : Nat
  /-- `realloc`/`free`: the block's index in `L`. -/
  idx : Nat
  stackLo : BitVec 64

/-- The precondition common to every allocator call at the entry state `s`: the representation
holds; the caller's secret memory lies in live blocks and `others`; the argument register `x0`
and the return address `x30` are public (`calloc` and `realloc` also ask `x1`); the stack has `heapStackNeed` bytes below `sp` above
`stackLo` (`StackOk`), all in `others`. -/
def HeapCallPre (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (p : HeapArgs) (s : State) : Prop :=
  Inv env p.L p.R p.b p.n p.t s ∧
  (∀ a, p.sec.mem a → InLive p.L a ∨ env.others a) ∧
  ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 30 ∧
  StackOk p.stackLo heapStackNeed s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a

/-- Memory a call may change: the allocator's own memory (outside the image: neither a live block
nor `others`; in the image: `HeapStatic`), the stack below `sp`, `errno`, and the bytes `extra` of
the call (a block being freed, or what a caller's own contract adds). -/
def HeapCallFp (env : HeapEnv) (L : Live) (lo : BitVec 64) (s₀ : State)
    (extra : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  (¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ stackBelow lo s₀.sp a ∨
    InErrno a ∨ extra a

/-- The postcondition common to every allocator call: an AAPCS64 return, memory unchanged outside
the footprint (whose bytes `extra` the call or its caller's contract adds), permissions and VM
metadata unchanged in `others` and in the live blocks except the block `freed` being released, and
the operating-system state unchanged except the program break and the physical budget. -/
def HeapCallPost (env : HeapEnv) (L : Live) (lo : BitVec 64) (extra freed : BitVec 64 → Prop)
    (s₀ s : State) : Prop :=
  AbiReturn s₀ s ∧ MemFrame (HeapCallFp env L lo s₀ extra) s₀ s ∧
  PermKept (fun a => env.others a ∨ (InLive L a ∧ ¬ freed a)) s₀ s ∧
  s.os.brkStart = s₀.os.brkStart ∧
  s.os.fs = s₀.os.fs ∧ s.os.trace = s₀.os.trace ∧ s.os.sigActions = s₀.os.sigActions ∧
  s.os.sigAltStack = s₀.os.sigAltStack ∧ s.os.sigMask = s₀.os.sigMask ∧
  s.os.sigPending = s₀.os.sigPending

/-- The block at index `i` of `L`, if any. -/
def blockAt (L : Live) (i : Nat) : Option (BitVec 64 × Nat) := L[i]?

/-- The secrets after an allocator call: the caller's, plus the caller-saved registers except
`x0` (`Secrets.afterCall`), and the stack below the entry `sp` (the allocator saves callee-saved
registers there, which may hold the caller's secrets). -/
def heapSecOut (p : HeapArgs) (s₀ : State) : Secrets :=
  Secrets.afterCall p.sec (fun i => i = 0#5) (stackBelow p.stackLo s₀.sp)

/-- The allocator family over the program `prog` (a `kernelProgram k`): the clauses an `Inv`
must meet. -/
structure HeapOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop where
  /-- Start: from a start state, with physical memory for the credits and the reserve and a
  pigeonhole-sized VA account (credits and reserve), the allocator holds no blocks. -/
  init : ∀ env s R b n t I T, HeapInit s → HeapEnvOk env s →
    b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T → HeapVaFits R n t I T →
    Inv env [] R b n t s
  /-- Other code's work between calls keeps the representation. -/
  frame : ∀ env L R b n t s s', Inv env L R b n t s → HeapFrame env L s s' →
    Inv env L R b n t s'
  /-- Credits can be given up. -/
  mono : ∀ env L R b n t b' n' t' s, Inv env L R b n t s → b' ≤ b → n' ≤ n → t' ≤ t →
    Inv env L R b' n' t' s
  /-- Live blocks lie below 2^48, are disjoint from each other, from `others` and from the static
  image, and stay mapped read-write. -/
  live : ∀ env L R b n t s, Inv env L R b n t s →
    L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) ∧
    ∀ e ∈ L, e.1.toNat + e.2 ≤ 2 ^ 48 ∧
      ∀ a, InRange e.1 e.2 a → IsRw s.mem a ∧ ¬ env.others a ∧ ¬ InImage a
  /-- `malloc(req)`, `1 ≤ req ≤ R`, within the credits: returns a fresh block. -/
  malloc : ∀ env, CtCall prog mallocAddr
    (fun p s => HeapCallPre Inv env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
      1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
      mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      let ptr := s.regs.read 0
      FreshBlock env.others p.L s.mem ptr p.req ∧
      Inv env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s)
  /-- `calloc(req, req2)`, `1 ≤ req * req2 ≤ R`: returns a fresh zeroed block. -/
  calloc : ∀ env, CtCall prog callocAddr
    (fun p s => HeapCallPre Inv env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
      ¬ p.sec.regs 1 ∧ s.regs.read 1 = BitVec.ofNat 64 p.req2 ∧ p.req < 2 ^ 64 ∧ p.req2 < 2 ^ 64 ∧
      1 ≤ p.req * p.req2 ∧ p.req * p.req2 ≤ p.R ∧ mallocPhysCost (p.req * p.req2) ≤ p.b ∧
      mapCountCost (p.req * p.req2) ≤ p.n ∧ mapByteCost (p.req * p.req2) ≤ p.t)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      let ptr := s.regs.read 0
      let sz := p.req * p.req2
      FreshBlock env.others p.L s.mem ptr sz ∧
      (∀ a, InRange ptr sz a → s.mem.read8 a = 0#8) ∧
      Inv env (p.L ++ [(ptr, sz)]) p.R (p.b - mallocPhysCost sz)
        (p.n - mapCountCost sz) (p.t - mapByteCost sz) s)
  /-- `realloc(NULL, req)`, `1 ≤ req ≤ R`, within the credits: as `malloc(req)`. -/
  realloc_null : ∀ env, CtCall prog reallocAddr
    (fun p s => HeapCallPre Inv env p s ∧ s.regs.read 0 = 0#64 ∧
      ¬ p.sec.regs 1 ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧
      1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
      mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      let ptr := s.regs.read 0
      FreshBlock env.others p.L s.mem ptr p.req ∧
      Inv env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s)
  /-- `realloc(ptr, req)` of the live block at index `idx` (holding no secret), `1 ≤ req ≤ R`:
  returns a block holding the old block's first `min old req` bytes; the old block is released
  and its credits refunded (the four extra mapping credits cover a move and are refunded too). -/
  realloc : ∀ env, CtCall prog reallocAddr
    (fun p s => HeapCallPre Inv env p s ∧
      (∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
        ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a) ∧
      ¬ p.sec.regs 1 ∧ s.regs.read 1 = BitVec.ofNat 64 p.req ∧ 1 ≤ p.req ∧ p.req ≤ p.R ∧
      mallocPhysCost p.req ≤ p.b ∧ mapCountCost p.req + 4 ≤ p.n ∧ mapByteCost p.req ≤ p.t)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s =>
      ∃ e, blockAt p.L p.idx = some e ∧
      HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
      let ptr := s.regs.read 0
      let L' := p.L.eraseIdx p.idx
      FreshBlock env.others L' s.mem ptr p.req ∧
      (∀ j < min e.2 p.req,
        s.mem.read8 (ptr + BitVec.ofNat 64 j) = s₀.mem.read8 (e.1 + BitVec.ofNat 64 j)) ∧
      Inv env (L' ++ [(ptr, p.req)]) p.R
        (p.b - mallocPhysCost p.req + freePhysRefund e.2)
        (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2) s)
  /-- `free(NULL)` does nothing. -/
  free_null : ∀ env, CtCall prog freeAddr
    (fun p s => HeapCallPre Inv env p s ∧ s.regs.read 0 = 0#64)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      Inv env p.L p.R p.b p.n p.t s)
  /-- `free(ptr)` of the live block at index `idx`, holding no secret: releases it and refunds its
  credits. -/
  free : ∀ env, CtCall prog freeAddr
    (fun p s => HeapCallPre Inv env p s ∧
      ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
        ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
      HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
      Inv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
        (p.t + mapByteCost e.2) s)

end ChachaPolyCt



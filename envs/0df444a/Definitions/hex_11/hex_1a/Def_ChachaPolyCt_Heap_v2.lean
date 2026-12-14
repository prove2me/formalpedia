-- Prove2me | Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
-- name    : ChachaPolyCt_Heap_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T02:10:41.787163+00:00
-- url     : https://prove2.me/theorems/111a6f17-1261-53d1-b9ea-3ba491985355
-- title:
--   musl's allocator as a constant-time family of calls, with auxv off the image (HeapEnvOk_v2, HeapOk_v2)
-- statement:
--   A repair of bundle `ChachaPolyCt_Heap` (milestone M1, `ChachaPolyCt.exists_heapOk`), which is false as published: its environment condition `HeapEnvOk` keeps the `auxv` vector and its `AT_RANDOM` seed off the memory other code owns (`others`) but not off the executable's image, and its frame `HeapFrame` lets other code rewrite image bytes outside the allocator's statics and `FrozenStatic`. A vector placed in writable image memory may then be rewritten between calls, and the first allocation, which reads the seed in `get_random_secret`, can fault.
--
--   - `HeapEnvOk_v2 env s`: `HeapEnvOk env s`, and for the vector at `libc.auxv` (the word at `libcAddr + 8`) and every prefix of non-terminating entries, the entries up to and including the next one lie off the executable's image (`¬ InImage`), and when that entry is `AT_RANDOM` (type 25) the 16 bytes of its seed lie off the image too. This mirrors `HeapEnvOk`'s clauses with `¬ InImage` in place of `¬ env.others`. In the real program the vector and the seed are on the initial stack.
--   - `HeapOk_v2 prog Inv`: `HeapOk` with `HeapEnvOk_v2` in place of `HeapEnvOk` in the start clause `init`; the other clauses (`frame`, `mono`, `live`, `malloc`, `calloc`, `realloc_null`, `realloc`, `free_null`, `free`) are `HeapOk`'s word for word.
-- source:
--   musl 1.2.5 (https://musl.libc.org/releases/musl-1.2.5.tar.gz), src/malloc/mallocng (malloc, calloc, realloc, free); the allocator environment with auxv and the AT_RANDOM seed off the image (repair of ChachaPolyCt_Heap)

import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap

/-!
# The allocator family with `auxv` off the image (milestone M1, second form)

`Def_ChachaPolyCt_Heap`'s environment condition `HeapEnvOk` keeps the `auxv` vector and its
`AT_RANDOM` seed off the memory other code owns (`others`), but not off the executable's image. Its
frame `HeapFrame` lets other code rewrite image bytes outside the allocator's statics and
`FrozenStatic`, so a vector placed in writable image memory may change between calls, and the
first allocation (which reads the seed) can fault.

`HeapEnvOk_v2` adds that the vector and every `AT_RANDOM` seed lie off the image. `HeapOk_v2` is
`HeapOk` with `HeapEnvOk_v2` in its start clause.
-/

namespace ChachaPolyCt

open Arm64

/-- `HeapEnvOk`, with the `auxv` vector and its `AT_RANDOM` seed also off the executable's image. -/
def HeapEnvOk_v2 (env : HeapEnv) (s : State) : Prop :=
  HeapEnvOk env s ∧
  ∀ (auxv : BitVec 64) (k : Nat) (rnd : Nat),
    readLe s.mem (libcAddr + 8#64) 8 = auxv.toNat →
    (∀ i < k, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
    (∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a) ∧
    (readLe s.mem (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
      readLe s.mem (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd →
      ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a)

/-- `HeapOk` with `HeapEnvOk_v2` in place of `HeapEnvOk` in the start clause `init`; every other
clause is `HeapOk`'s, word for word. -/
structure HeapOk_v2 (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop where
  /-- Start: from a start state, with physical memory for the credits and the reserve and a
  pigeonhole-sized VA account (credits and reserve), the allocator holds no blocks. -/
  init : ∀ env s R b n t I T, HeapInit s → HeapEnvOk_v2 env s →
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



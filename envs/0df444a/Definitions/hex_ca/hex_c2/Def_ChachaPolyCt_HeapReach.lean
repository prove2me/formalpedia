-- Prove2me | Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach
-- name    : ChachaPolyCt_HeapReach
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T16:48:45.926953+00:00
-- url     : https://prove2.me/theorems/cac2a016-5f8c-5c36-bff3-2ad202305ac3
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 by call — the allocator's reachable states
-- statement:
--   Definitions for proving milestone M1 of the BoringSSL ChaCha20-Poly1305 constant-time mission (`ChachaPolyCt.exists_heapOk`: for every deterministic kernel `k` with `KernelOk k`, some representation `HInv` meets `HeapOk (kernelProgram k) HInv`, the constant-time contracts of musl 1.2.5 mallocng's `malloc`, `calloc`, `realloc` and `free` in the driver) one allocator call at a time.
--
--   - `HeapLive env L s`: the live blocks `L` are pairwise disjoint, end at or below 2^48, and every byte of them is mapped read-write (`IsRw`) and lies outside `env.others` and the executable's image. This is the conclusion of `HeapOk`'s `live` clause.
--   - `HeapEntry entry s`: `s` is an entry state of a call to `entry` as `CtCall` admits one. It runs at `entry` with the image loaded (`ImageLoaded`), is not already at its own return, and satisfies the shared environment `EnvOk`. Its `PSTATE.DIT` is set, its stack pointer is 16-byte aligned, and its return address `x30` is one of `returnSites entry`.
--   - `HeapStackPre env p s`: the stack clauses of `HeapCallPre`. These are `StackOk p.stackLo heapStackNeed s` and every stack byte from `p.stackLo` up to `sp` lying in `env.others`.
--   - `HeapReturn prog s₀ s`: some run of `prog` from `s₀` reaches `s` as its first `CallStop` state (the return address with the entry stack pointer, or the end of the process).
--   - `HeapReach prog env L R b n t s`: an inductive predicate on the representation indices of `HeapOk` (environment, live blocks, largest request, physical, mapping and byte credits) and the state. It holds at a start state whenever `HeapOk.init` admits one (`init`). It is kept by other code's work between calls (`HeapFrame`, `frame`) and by giving up credits (`mono`). It holds at the first return `s` of each of the six allocator calls entered from a `HeapReach` state `s₀`. The call must be entered as `HeapOk`'s contract admits it (`HeapEntry`, `HeapStackPre`, the argument registers and the request and credit bounds of that contract, and for `realloc(ptr, req)` and `free(ptr)` the block `e` at index `p.idx` of the live list with `x0 = e.1`). The live list after the call must satisfy `HeapLive` at `s`. The indices after the call are those of the contract's postcondition, for example `p.L ++ [(x0 at s, req)]` with each credit reduced by the request's cost after `malloc`. Secrets play no part: the constructors ask none of the contracts' secrecy clauses.
--   - `HeapMallocOk prog Inv`, `HeapCallocOk`, `HeapReallocNullOk`, `HeapReallocOk`, `HeapFreeNullOk`, `HeapFreeOk`: the six call clauses of the structure `HeapOk prog Inv` (fields `malloc`, `calloc`, `realloc_null`, `realloc`, `free_null`, `free`), copied word for word as separate propositions over `prog` and `Inv`.
--
--   M1 follows from the six statements `ChachaPolyCt.heapReach_<call>Ok` (each call clause for `Inv := HeapReach (kernelProgram k)`): `init`, `frame` and `mono` are constructors, and `live` holds by induction, since each call constructor carries `HeapLive`.
--
--   **Repaired 2026-12-14.** `HeapEnvOk` keeps the auxv vector and the AT_RANDOM seed off `others` only, so they may lie in writable image memory, which `HeapFrame` lets other code rewrite; the first allocation then faults, and no representation meets `HeapOk` ([`exists_heapOk`](https://prove2.me/theorems/f027d288-c762-5c28-b325-5a0f89310008) is disproved). The reachability invariant with `HeapEnvOk_v2` in its base case is `HeapReach_v2`, bundle [`ChachaPolyCt_HeapReach_v2`](https://prove2.me/theorems/bb23fb01-c64b-5e9c-8888-6d60cc809f70).
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's reachable states and HeapOk's call clauses (a step of the proof of ChachaPolyCt.exists_heapOk)

import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap

/-!
# The allocator's reachable states, and `HeapOk`'s call clauses one by one

Milestone M1 of the BoringSSL ChaCha20-Poly1305 constant-time mission
(`ChachaPolyCt.exists_heapOk`) asks for a representation `Inv` meeting `HeapOk`. `HeapReach prog`
names the states the allocator can be in, built from a start state (`HeapInit`) by
other code's work (`HeapFrame`), giving up credits, and returns of `malloc`, `calloc`, `realloc`
and `free` calls entered as `HeapOk`'s contracts admit, with the live blocks after each call
disjoint, below 2^48, mapped read-write and off `others` and the image (`HeapLive`).

`HeapMallocOk prog Inv` … `HeapFreeOk prog Inv` are `HeapOk`'s six call clauses, word for word,
as separate propositions.
-/

namespace ChachaPolyCt

open Arm64

/-- The live blocks `L` in state `s`: pairwise disjoint, below 2^48, every byte mapped read-write
and outside `env.others` and the executable's image (`HeapOk.live`'s conclusion). -/
def HeapLive (env : HeapEnv) (L : Live) (s : State) : Prop :=
  L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) ∧
  ∀ e ∈ L, e.1.toNat + e.2 ≤ 2 ^ 48 ∧
    ∀ a, InRange e.1 e.2 a → IsRw s.mem a ∧ ¬ env.others a ∧ ¬ InImage a

/-- `s` is an entry state of a call to `entry` as `CtCall` admits it: running at `entry` with the
image loaded, not already at its own return, in the shared environment (`EnvOk`), `PSTATE.DIT`
set, the stack pointer 16-byte aligned and the return address one of `entry`'s return sites. -/
def HeapEntry (entry : BitVec 64) (s : State) : Prop :=
  s.pc = entry ∧ s.status = .Running ∧ ImageLoaded s ∧ ¬ CallStop s s ∧
  EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites entry

/-- The stack clauses of `HeapCallPre`: `heapStackNeed` bytes below `sp` above `p.stackLo`, all in
`others`. -/
def HeapStackPre (env : HeapEnv) (p : HeapArgs) (s : State) : Prop :=
  StackOk p.stackLo heapStackNeed s ∧ ∀ a, stackBelow p.stackLo s.sp a → env.others a

/-- `s` is the first return (`CallStop`) of a run of `prog` from the call's entry state `s₀`. -/
def HeapReturn (prog : Program) (s₀ s : State) : Prop :=
  ∃ tr, RunTo prog (CallStop s₀) s₀ s tr

/-- The allocator's reachable states under `prog`, with their representation indices: environment,
live blocks, largest request, physical, mapping and byte credits (as in `HeapOk`). -/
inductive HeapReach (prog : Program) :
    HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop where
  /-- A start state, as `HeapOk.init` admits it. -/
  | init {env : HeapEnv} {s : State} {R b n t I T : Nat} :
      HeapInit s → HeapEnvOk env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T →
      HeapReach prog env [] R b n t s
  /-- Other code's work between calls. -/
  | frame {env : HeapEnv} {L : Live} {R b n t : Nat} {s s' : State} :
      HeapReach prog env L R b n t s → HeapFrame env L s s' →
      HeapReach prog env L R b n t s'
  /-- Giving up credits. -/
  | mono {env : HeapEnv} {L : Live} {R b n t b' n' t' : Nat} {s : State} :
      HeapReach prog env L R b n t s → b' ≤ b → n' ≤ n → t' ≤ t →
      HeapReach prog env L R b' n' t' s
  /-- The return of `malloc(req)`. -/
  | malloc {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach prog env p.L p.R p.b p.n p.t s₀ → HeapEntry mallocAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = BitVec.ofNat 64 p.req →
      1 ≤ p.req → p.req ≤ p.R → mallocPhysCost p.req ≤ p.b →
      mapCountCost p.req ≤ p.n → mapByteCost p.req ≤ p.t →
      HeapReturn prog s₀ s → HeapLive env (p.L ++ [(s.regs.read 0, p.req)]) s →
      HeapReach prog env (p.L ++ [(s.regs.read 0, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s
  /-- The return of `calloc(req, req2)`. -/
  | calloc {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach prog env p.L p.R p.b p.n p.t s₀ → HeapEntry callocAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = BitVec.ofNat 64 p.req →
      s₀.regs.read 1 = BitVec.ofNat 64 p.req2 → p.req < 2 ^ 64 → p.req2 < 2 ^ 64 →
      1 ≤ p.req * p.req2 → p.req * p.req2 ≤ p.R → mallocPhysCost (p.req * p.req2) ≤ p.b →
      mapCountCost (p.req * p.req2) ≤ p.n → mapByteCost (p.req * p.req2) ≤ p.t →
      HeapReturn prog s₀ s → HeapLive env (p.L ++ [(s.regs.read 0, p.req * p.req2)]) s →
      HeapReach prog env (p.L ++ [(s.regs.read 0, p.req * p.req2)]) p.R
        (p.b - mallocPhysCost (p.req * p.req2)) (p.n - mapCountCost (p.req * p.req2))
        (p.t - mapByteCost (p.req * p.req2)) s
  /-- The return of `realloc(NULL, req)`. -/
  | realloc_null {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach prog env p.L p.R p.b p.n p.t s₀ → HeapEntry reallocAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = 0#64 → s₀.regs.read 1 = BitVec.ofNat 64 p.req →
      1 ≤ p.req → p.req ≤ p.R → mallocPhysCost p.req ≤ p.b →
      mapCountCost p.req ≤ p.n → mapByteCost p.req ≤ p.t →
      HeapReturn prog s₀ s → HeapLive env (p.L ++ [(s.regs.read 0, p.req)]) s →
      HeapReach prog env (p.L ++ [(s.regs.read 0, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s
  /-- The return of `realloc(ptr, req)` of the live block `e` at index `p.idx`. -/
  | realloc {env : HeapEnv} {s₀ s : State} (p : HeapArgs) (e : BitVec 64 × Nat) :
      HeapReach prog env p.L p.R p.b p.n p.t s₀ → HeapEntry reallocAddr s₀ →
      HeapStackPre env p s₀ → blockAt p.L p.idx = some e → s₀.regs.read 0 = e.1 →
      s₀.regs.read 1 = BitVec.ofNat 64 p.req → 1 ≤ p.req → p.req ≤ p.R →
      mallocPhysCost p.req ≤ p.b → mapCountCost p.req + 4 ≤ p.n → mapByteCost p.req ≤ p.t →
      HeapReturn prog s₀ s →
      HeapLive env (p.L.eraseIdx p.idx ++ [(s.regs.read 0, p.req)]) s →
      HeapReach prog env (p.L.eraseIdx p.idx ++ [(s.regs.read 0, p.req)]) p.R
        (p.b - mallocPhysCost p.req + freePhysRefund e.2)
        (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2) s
  /-- The return of `free(NULL)`. -/
  | free_null {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach prog env p.L p.R p.b p.n p.t s₀ → HeapEntry freeAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = 0#64 →
      HeapReturn prog s₀ s → HeapLive env p.L s →
      HeapReach prog env p.L p.R p.b p.n p.t s
  /-- The return of `free(ptr)` of the live block `e` at index `p.idx`. -/
  | free {env : HeapEnv} {s₀ s : State} (p : HeapArgs) (e : BitVec 64 × Nat) :
      HeapReach prog env p.L p.R p.b p.n p.t s₀ → HeapEntry freeAddr s₀ →
      HeapStackPre env p s₀ → blockAt p.L p.idx = some e → s₀.regs.read 0 = e.1 →
      HeapReturn prog s₀ s → HeapLive env (p.L.eraseIdx p.idx) s →
      HeapReach prog env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2)
        (p.n + mapCountCost e.2) (p.t + mapByteCost e.2) s

/-! ## `HeapOk`'s call clauses, one proposition each -/

/-- `HeapOk.malloc`. -/
def HeapMallocOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop :=
  ∀ env, CtCall prog mallocAddr
    (fun p s => HeapCallPre Inv env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
      1 ≤ p.req ∧ p.req ≤ p.R ∧ mallocPhysCost p.req ≤ p.b ∧
      mapCountCost p.req ≤ p.n ∧ mapByteCost p.req ≤ p.t)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      let ptr := s.regs.read 0
      FreshBlock env.others p.L s.mem ptr p.req ∧
      Inv env (p.L ++ [(ptr, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s)

/-- `HeapOk.calloc`. -/
def HeapCallocOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop :=
  ∀ env, CtCall prog callocAddr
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

/-- `HeapOk.realloc_null`. -/
def HeapReallocNullOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop :=
  ∀ env, CtCall prog reallocAddr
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

/-- `HeapOk.realloc`. -/
def HeapReallocOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop :=
  ∀ env, CtCall prog reallocAddr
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

/-- `HeapOk.free_null`. -/
def HeapFreeNullOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop :=
  ∀ env, CtCall prog freeAddr
    (fun p s => HeapCallPre Inv env p s ∧ s.regs.read 0 = 0#64)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      Inv env p.L p.R p.b p.n p.t s)

/-- `HeapOk.free`. -/
def HeapFreeOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop :=
  ∀ env, CtCall prog freeAddr
    (fun p s => HeapCallPre Inv env p s ∧
      ∃ e, blockAt p.L p.idx = some e ∧ s.regs.read 0 = e.1 ∧
        ∀ a, InRange e.1 e.2 a → ¬ p.sec.mem a)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
      HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
      Inv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
        (p.t + mapByteCost e.2) s)

end ChachaPolyCt



-- Prove2me | Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2
-- name    : ChachaPolyCt_HeapReach_v2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T02:21:14.694848+00:00
-- url     : https://prove2.me/theorems/bb23fb01-c64b-5e9c-8888-6d60cc809f70
-- title:
--   BoringSSL ChaCha20-Poly1305 constant time, M1 by call — the allocator's reachable states from HeapEnvOk_v2 starts
-- statement:
--   A companion of bundle `ChachaPolyCt_Heap_v2` for the cut of milestone M1 by allocator call (bundle `ChachaPolyCt_HeapReach`). `HeapReach_v2 prog env L R b n t s` is `HeapReach` with the start constructor `init` asking for `HeapEnvOk_v2` (the `auxv` vector and its `AT_RANDOM` seed off the executable's image) in place of `HeapEnvOk`; the other constructors (other code's work under `HeapFrame`, giving up credits, and the returns of `malloc`, `calloc`, `realloc(NULL, ·)`, `realloc`, `free(NULL)` and `free` calls entered as the contracts admit) are unchanged. The call clauses `HeapMallocOk` … `HeapFreeOk` of `ChachaPolyCt_HeapReach` are used with `HeapReach_v2` as the representation.
-- source:
--   the driver of the BoringSSL ChaCha20-Poly1305 constant-time mission, driver/script.c (https://github.com/dbenbenn/chacha20-poly1305-boringssl-ct-public/tree/26e61206), linked statically against musl 1.2.5 (mallocng), the allocator's reachable states and HeapOk's call clauses (a step of the proof of ChachaPolyCt.exists_heapOk); from starts meeting HeapEnvOk_v2

import Definitions.hex_ca.hex_c2.Def_ChachaPolyCt_HeapReach
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2

/-!
# The allocator's reachable states, from starts meeting `HeapEnvOk_v2`

`HeapReach_v2 prog` is `Def_ChachaPolyCt_HeapReach`'s `HeapReach prog` with the start constructor
asking for `HeapEnvOk_v2` (bundle `Def_ChachaPolyCt_Heap_v2`: the `auxv` vector and its
`AT_RANDOM` seed off the executable's image). The call clauses `HeapMallocOk` … `HeapFreeOk` are
used as they are.
-/

namespace ChachaPolyCt

open Arm64

/-- `HeapReach` with `HeapEnvOk_v2` in place of `HeapEnvOk` in its start constructor `init`;
every other constructor is `HeapReach`'s. -/
inductive HeapReach_v2 (prog : Program) :
    HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop where
  /-- A start state, as `HeapOk.init` admits it. -/
  | init {env : HeapEnv} {s : State} {R b n t I T : Nat} :
      HeapInit s → HeapEnvOk_v2 env s →
      b + heapInitReserve + vaReserveBytes n ≤ s.physMemAvail → MappedWithin s.mem I T →
      HeapVaFits R n t I T →
      HeapReach_v2 prog env [] R b n t s
  /-- Other code's work between calls. -/
  | frame {env : HeapEnv} {L : Live} {R b n t : Nat} {s s' : State} :
      HeapReach_v2 prog env L R b n t s → HeapFrame env L s s' →
      HeapReach_v2 prog env L R b n t s'
  /-- Giving up credits. -/
  | mono {env : HeapEnv} {L : Live} {R b n t b' n' t' : Nat} {s : State} :
      HeapReach_v2 prog env L R b n t s → b' ≤ b → n' ≤ n → t' ≤ t →
      HeapReach_v2 prog env L R b' n' t' s
  /-- The return of `malloc(req)`. -/
  | malloc {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s₀ → HeapEntry mallocAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = BitVec.ofNat 64 p.req →
      1 ≤ p.req → p.req ≤ p.R → mallocPhysCost p.req ≤ p.b →
      mapCountCost p.req ≤ p.n → mapByteCost p.req ≤ p.t →
      HeapReturn prog s₀ s → HeapLive env (p.L ++ [(s.regs.read 0, p.req)]) s →
      HeapReach_v2 prog env (p.L ++ [(s.regs.read 0, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s
  /-- The return of `calloc(req, req2)`. -/
  | calloc {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s₀ → HeapEntry callocAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = BitVec.ofNat 64 p.req →
      s₀.regs.read 1 = BitVec.ofNat 64 p.req2 → p.req < 2 ^ 64 → p.req2 < 2 ^ 64 →
      1 ≤ p.req * p.req2 → p.req * p.req2 ≤ p.R → mallocPhysCost (p.req * p.req2) ≤ p.b →
      mapCountCost (p.req * p.req2) ≤ p.n → mapByteCost (p.req * p.req2) ≤ p.t →
      HeapReturn prog s₀ s → HeapLive env (p.L ++ [(s.regs.read 0, p.req * p.req2)]) s →
      HeapReach_v2 prog env (p.L ++ [(s.regs.read 0, p.req * p.req2)]) p.R
        (p.b - mallocPhysCost (p.req * p.req2)) (p.n - mapCountCost (p.req * p.req2))
        (p.t - mapByteCost (p.req * p.req2)) s
  /-- The return of `realloc(NULL, req)`. -/
  | realloc_null {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s₀ → HeapEntry reallocAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = 0#64 → s₀.regs.read 1 = BitVec.ofNat 64 p.req →
      1 ≤ p.req → p.req ≤ p.R → mallocPhysCost p.req ≤ p.b →
      mapCountCost p.req ≤ p.n → mapByteCost p.req ≤ p.t →
      HeapReturn prog s₀ s → HeapLive env (p.L ++ [(s.regs.read 0, p.req)]) s →
      HeapReach_v2 prog env (p.L ++ [(s.regs.read 0, p.req)]) p.R (p.b - mallocPhysCost p.req)
        (p.n - mapCountCost p.req) (p.t - mapByteCost p.req) s
  /-- The return of `realloc(ptr, req)` of the live block `e` at index `p.idx`. -/
  | realloc {env : HeapEnv} {s₀ s : State} (p : HeapArgs) (e : BitVec 64 × Nat) :
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s₀ → HeapEntry reallocAddr s₀ →
      HeapStackPre env p s₀ → blockAt p.L p.idx = some e → s₀.regs.read 0 = e.1 →
      s₀.regs.read 1 = BitVec.ofNat 64 p.req → 1 ≤ p.req → p.req ≤ p.R →
      mallocPhysCost p.req ≤ p.b → mapCountCost p.req + 4 ≤ p.n → mapByteCost p.req ≤ p.t →
      HeapReturn prog s₀ s →
      HeapLive env (p.L.eraseIdx p.idx ++ [(s.regs.read 0, p.req)]) s →
      HeapReach_v2 prog env (p.L.eraseIdx p.idx ++ [(s.regs.read 0, p.req)]) p.R
        (p.b - mallocPhysCost p.req + freePhysRefund e.2)
        (p.n - mapCountCost p.req + mapCountCost e.2) (p.t - mapByteCost p.req + mapByteCost e.2) s
  /-- The return of `free(NULL)`. -/
  | free_null {env : HeapEnv} {s₀ s : State} (p : HeapArgs) :
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s₀ → HeapEntry freeAddr s₀ →
      HeapStackPre env p s₀ → s₀.regs.read 0 = 0#64 →
      HeapReturn prog s₀ s → HeapLive env p.L s →
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s
  /-- The return of `free(ptr)` of the live block `e` at index `p.idx`. -/
  | free {env : HeapEnv} {s₀ s : State} (p : HeapArgs) (e : BitVec 64 × Nat) :
      HeapReach_v2 prog env p.L p.R p.b p.n p.t s₀ → HeapEntry freeAddr s₀ →
      HeapStackPre env p s₀ → blockAt p.L p.idx = some e → s₀.regs.read 0 = e.1 →
      HeapReturn prog s₀ s → HeapLive env (p.L.eraseIdx p.idx) s →
      HeapReach_v2 prog env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2)
        (p.n + mapCountCost e.2) (p.t + mapByteCost e.2) s

/-! ## `HeapOk`'s call clauses, one proposition each -/

end ChachaPolyCt



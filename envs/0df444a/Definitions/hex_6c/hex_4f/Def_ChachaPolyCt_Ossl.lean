-- Prove2me | Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
-- name    : ChachaPolyCt_Ossl
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-13T15:23:02.91289+00:00
-- url     : https://prove2.me/theorems/6c4fd85c-1ee2-563e-8d5d-3616cf434440
-- title:
--   OPENSSL_malloc and OPENSSL_free as constant-time calls (OsslOk)
-- statement:
--   `OsslOk prog HInv`: over any allocator representation `HInv`, `OPENSSL_malloc(req)` returns `u` such that `(u - 8, req + 8)` is a fresh allocator block whose first 8 bytes hold `req`, within the credits of `malloc(req + 8)`; `OPENSSL_free(NULL)` does nothing; `OPENSSL_free(u)` of such a block frees it, refunding its credits, and its bytes are public afterwards (the code wipes it before freeing; the contract states the consequence, not the zero bytes, since the allocator may write the freed memory). The weak hooks `OPENSSL_memory_alloc`, `OPENSSL_memory_free` and `OPENSSL_memory_get_size` are absent (their GOT words are zero), a precondition (`OsslHookBytes`). `include/openssl/mem.h`: “OPENSSL_free does nothing if `ptr` is NULL. Otherwise it zeros out the memory allocated at `ptr` and frees it along with the private data. It must only be used on `ptr` values obtained from `OPENSSL_malloc`”
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (OPENSSL_malloc, OPENSSL_free)

import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap

/-!
# BoringSSL's allocation wrappers: `OPENSSL_malloc` and `OPENSSL_free`

`OsslOk prog HInv` says that `OPENSSL_malloc` and `OPENSSL_free` of the driver ELF meet
constant-time contracts (`CtCall`) over the allocator representation `HInv` (any `HInv` meeting
`HeapOk`). Milestone M6 states
`∀ k, KernelOk k → ∀ HInv, HeapOk (kernelProgram k) HInv → OsslOk (kernelProgram k) HInv`.
No representation of its own is needed: an `OPENSSL_malloc` block is an allocator block with an
8-byte prefix holding the requested size.

Source: `crypto/mem.cc` of the BoringSSL tree the driver links (`OPENSSL_MALLOC_PREFIX = 8`).
`OPENSSL_malloc(n)` calls `malloc(n + 8)`, stores `n` in the first 8 bytes and returns the address
after them. `OPENSSL_free(u)` reads the size `n` at `u - 8`, zeroes the `n + 8` bytes from `u - 8`
(`OPENSSL_cleanse`) and calls `free(u - 8)`. Both first test the weak hooks `OPENSSL_memory_alloc`
and `OPENSSL_memory_free`, which this program does not define: the linker left their GOT words
zero. The GOT is in a writable segment (musl does not write-protect `RELRO` in a static
executable), so the contracts ask that those two words be zero and owned by other code.

Secrets. Because `OPENSSL_free` wipes the block before releasing it, the block may hold secrets
(its prefix, the size, may not): after the call the block's bytes leave the secret set. This is
why the driver allocates every secret-holding buffer with `OPENSSL_malloc`: a plain `free` of a
secret block would break the allocator's precondition (`mallocng` branches on stale bytes of
reused memory).
-/

namespace ChachaPolyCt

open Arm64

/-! ## Addresses (`nm` of `driver/script.elf`) -/

/-- `OPENSSL_malloc`. -/
def osslMallocAddr : BitVec 64 := 0x1006120#64
/-- `OPENSSL_free`. -/
def osslFreeAddr : BitVec 64 := 0x1006198#64
/-- The GOT words of the weak symbols `OPENSSL_memory_alloc` (at this address) and
`OPENSSL_memory_free` (8 bytes on). -/
def osslHooksAddr : BitVec 64 := 0x100fe30#64

/-- The 16 bytes of the two weak-hook GOT words. -/
def OsslHookBytes (a : BitVec 64) : Prop :=
  InRange osslHooksAddr 16 a

/-- The weak hooks are absent: their GOT words are zero and readable (the GOT is `FrozenStatic`:
no call writes it). -/
def OsslHooksOff (s : State) : Prop :=
  ∀ a, OsslHookBytes a → IsReadable s.mem a ∧ s.mem.read8 a = 0#8

/-- The 8 bytes before `u`, the size prefix of an `OPENSSL_malloc` block. -/
def OsslPrefix (u : BitVec 64) (a : BitVec 64) : Prop :=
  InRange (u - 8#64) 8 a

/-- `u` is an `OPENSSL_malloc` block of `n` bytes in state `s`: the allocator block at index `i`
of `L` equals `(u - 8, n + 8)` and its prefix holds `n`. -/
def OsslBlock (L : Live) (i : Nat) (s : State) (u : BitVec 64) (n : Nat) : Prop :=
  blockAt L i = some (u - 8#64, n + 8) ∧ readLe s.mem (u - 8#64) 8 = n

/-- Stack bytes below `sp` any `OPENSSL_malloc`/`OPENSSL_free` call may use: its own frame
(32 bytes) and the allocator call's (ours). -/
def osslStackNeed : Nat := heapStackNeed + 64

/-- The precondition common to both wrappers: the allocator's (`HeapCallPre`), the weak hooks
absent and not secret, and `osslStackNeed` stack bytes below `sp` (`StackOk`), in `others`. -/
def OsslCallPre (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (p : HeapArgs) (s : State) : Prop :=
  HeapCallPre Inv env p s ∧ OsslHooksOff s ∧ (∀ a, OsslHookBytes a → ¬ p.sec.mem a) ∧
  StackOk p.stackLo osslStackNeed s

/-- The wrappers over the program `prog` and the allocator representation `HInv`. -/
structure OsslOk (prog : Program)
    (Inv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) : Prop where
  /-- `OPENSSL_malloc(req)`, `req + 8 ≤ R`, within the credits of `malloc(req + 8)`: returns
  `u` such that `(u - 8, req + 8)` is a fresh allocator block whose prefix holds `req`. -/
  malloc : ∀ env, CtCall prog osslMallocAddr
    (fun p s => OsslCallPre Inv env p s ∧ s.regs.read 0 = BitVec.ofNat 64 p.req ∧
      p.req + 8 < 2 ^ 64 ∧ p.req + 8 ≤ p.R ∧ mallocPhysCost (p.req + 8) ≤ p.b ∧
      mapCountCost (p.req + 8) ≤ p.n ∧ mapByteCost (p.req + 8) ≤ p.t)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      let u := s.regs.read 0
      FreshBlock env.others p.L s.mem (u - 8#64) (p.req + 8) ∧
      readLe s.mem (u - 8#64) 8 = p.req ∧
      Inv env (p.L ++ [(u - 8#64, p.req + 8)]) p.R (p.b - mallocPhysCost (p.req + 8))
        (p.n - mapCountCost (p.req + 8)) (p.t - mapByteCost (p.req + 8)) s)
  /-- `OPENSSL_free(NULL)` does nothing. -/
  free_null : ∀ env, CtCall prog osslFreeAddr
    (fun p s => OsslCallPre Inv env p s ∧ s.regs.read 0 = 0#64)
    (fun p => p.sec) (fun p s₀ _ => heapSecOut p s₀)
    (fun p s₀ s => HeapCallPost env p.L p.stackLo (fun _ => False) (fun _ => False) s₀ s ∧
      Inv env p.L p.R p.b p.n p.t s)
  /-- `OPENSSL_free(u)` of the `OPENSSL_malloc` block of `req` bytes at index `idx` of `L` (its
  prefix public; its other bytes may be secret): wipes and releases it, and its bytes are no
  longer secret; the block's credits are refunded. -/
  free : ∀ env, CtCall prog osslFreeAddr
    (fun p s => OsslCallPre Inv env p s ∧
      OsslBlock p.L p.idx s (s.regs.read 0) p.req ∧
      ∀ a, OsslPrefix (s.regs.read 0) a → ¬ p.sec.mem a)
    (fun p => p.sec)
    (fun p s₀ _ => (heapSecOut p s₀).minusMem (fun a => ∃ e, blockAt p.L p.idx = some e ∧ InRange e.1 e.2 a))
    (fun p s₀ s => ∃ e, blockAt p.L p.idx = some e ∧
      HeapCallPost env p.L p.stackLo (InRange e.1 e.2) (InRange e.1 e.2) s₀ s ∧
      Inv env (p.L.eraseIdx p.idx) p.R (p.b + freePhysRefund e.2) (p.n + mapCountCost e.2)
        (p.t + mapByteCost e.2) s)

end ChachaPolyCt



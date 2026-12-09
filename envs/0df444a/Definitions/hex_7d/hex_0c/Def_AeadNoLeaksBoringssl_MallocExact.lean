-- Prove2me | Definitions.hex_7d.hex_0c.Def_AeadNoLeaksBoringssl_MallocExact
-- name    : AeadNoLeaksBoringssl_MallocExact
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-09T20:15:47.844797+00:00
-- url     : https://prove2.me/theorems/7d0c5476-443f-5662-ae23-c58298cbff3c
-- title:
--   mem.h, OPENSSL_malloc — the contract with the exact allocator event of a successful call
-- statement:
--   `opensslMallocExactSpec fr Rep` is the contract `opensslMallocSpec` of bundle `AeadNoLeaksBoringssl_Spec` with one clause more on the branch where `OPENSSL_malloc(n)` returns a non-`NULL` pointer $p$: the execution trace the call leaves is the trace it started with followed by exactly one allocator event, the `malloc` of the block at $p - 8$ with $n + 8$ bytes, and no block at $p - 8$ was live in the allocator log before the call. Everything else is as in `opensslMallocSpec`: the precondition (the library state with the pool after the entry trace's log, and the frame), the `NULL` branch (only when $n + 8 \ge 2^{64}$ or the request does not fit, the library's blocks grown as by a lookup of the error state), the `OPENSSL_malloc` block and the $n$ owned bytes below $2^{48}$ on success, and the out-of-memory exit.
--
--   `opensslMallocSpec` allows the trace to gain any events that net to the same blocks (for instance a `malloc` and a `free` of some other block before the one returned); this contract fixes the log of a successful call as the single event. It is the clause the C library's `malloc` hook already gives (`Libc.AllocLog.mallocSpec`: the trace gains `malloc p n` and $p$ was not live), lifted through `OPENSSL_malloc`'s eight-byte size prefix.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/mem.h, lines 37-40 and crypto/mem.cc (OPENSSL_malloc): the contract opensslMallocSpec of the mission bundle AeadNoLeaksBoringssl_Spec with the exact allocator event of a successful call added; ours

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

/-!
# `OPENSSL_malloc` with the exact log of a successful call

`opensslMallocExactSpec` is the contract `opensslMallocSpec` of bundle `AeadNoLeaksBoringssl_Spec` with one
more clause: a call that returns a non-`NULL` pointer `p` for `n` bytes appends to the execution trace
exactly one event, `malloc (p - 8) (n + 8)`, and the block it names was not live before the call.
-/

namespace AeadNoLeaksBoringssl

open Arm64 Arm64.Obj Libc.AllocLog
open ChachaPolyBoringsslV2 (frame)

/-- `opensslMallocSpec`, and a call returning `p ≠ NULL` for `n` bytes leaves the trace it started with
followed by the single event `malloc (p - 8) (n + 8)`, the block at `p - 8` not being live in the log before
the call. -/
def opensslMallocExactSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) : Spec TlBlocks :=
  Spec.allowOomWhen
  { pre := fun o s0 => libState Rep env o (allocLog s0.trace) ∗ frame s0 fr
    post := fun o s0 sf =>
      let p := sf.readReg64 .x0
      let n := (s0.readReg64 .x0).toNat
      (if p = 0#64 then
        ⌜2 ^ 64 ≤ n + 8 ∨ ¬ env.A.fits (allocLog s0.trace) (n + 8)⌝ ∗ libAfter Rep env .create o [] [] s0 sf
       else
        ⌜sf.trace = s0.trace ++ [(AllocEv.malloc (p - 8#64) (n + 8)).toTrace] ∧
          liveAfter (allocLog s0.trace) (p - 8#64) = none⌝ ∗
        UserSpace.within (opensslBlock env.A p n ∗ memRegion p n) ∗
          libAfter Rep env .keep o [] [(p - 8#64, n + 8)] s0 sf) ∗
        frame s0 fr }
  (fun o s0 _ =>
    let n := (s0.readReg64 .x0).toNat
    (n + 8 < 2 ^ 64 ∧ NoRoom env s0 [n + 8]) ∨ (2 ^ 64 ≤ n + 8 ∧ NoRoom env s0 o.missing))

end AeadNoLeaksBoringssl



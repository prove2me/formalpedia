-- Prove2me | Definitions.hex_50.hex_4c.Def_AeadNoLeaksBoringssl_LeavesState
-- name    : AeadNoLeaksBoringssl_LeavesState
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-11T01:19:12.7457+00:00
-- url     : https://prove2.me/theorems/504cfada-fb03-5d32-af01-2ee60737dd7e
-- title:
--   e_chacha20poly1305.cc — openv_detached contracts with no bound on the library state
-- statement:
--   `glueOpenvStateSpec` and `xOpenvStateSpec` are the contracts of the static `chacha20_poly1305_openv_detached` and of the XChaCha20-Poly1305 method `aead_xchacha20_poly1305_openv_detached`, for the judgment `internalOkAll` of bundle `AeadNoLeaksBoringssl_Spec`. They state the same postconditions and out-of-memory conditions as `glueOpenvSpec` and `xOpenvLeafSpec` of bundle `AeadNoLeaksBoringssl_Leaves`. In the precondition, everything the call is given apart from the library state (the argument clauses and the stack frame) lies below $2^{48}$ (`UserSpace.within`), and so do the library's read-only data objects and the two weak allocator references' slots, stated as facts about their addresses. The library state carries no bound.
--
--   The reason: the call on the heap path of `EVP_AEAD_CTX_openv` follows an `OPENSSL_malloc`, after which the allocator's pool, part of the library state, has no known bound on its addresses. The ChaCha20-Poly1305 mission states its contracts of the same functions in this shape.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/e_chacha20poly1305.cc: the openv_detached glue and XChaCha method contracts that put no 2^48 bound on the library state, as the heap path of EVP_AEAD_CTX_openv needs; ours

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

/-!
# `openv_detached` leaf contracts that put no bound on the library state

Contracts of the static `chacha20_poly1305_openv_detached` and of the method
`aead_xchacha20_poly1305_openv_detached`, for the judgment `internalOkAll` of
`AeadNoLeaksBoringssl_Spec`. In each, everything the call is given apart from the library state (the
argument clauses and the stack frame) lies below `2^48` (`UserSpace.within`), and so do the library's
read-only data objects and the GOT slots of the two weak allocator references, stated as facts about
their addresses. The library state (`libState`) carries no bound, so that a caller can make the call
with the state as `OPENSSL_malloc` leaves it, whose allocator pool is not known to lie below `2^48`.
The postconditions and the out-of-memory conditions are those of `glueOpenvSpec` and
`xOpenvLeafSpec` of `AeadNoLeaksBoringssl_Leaves`.
-/

namespace AeadNoLeaksBoringssl

open Arm64 Arm64.Obj Libc.AllocLog
open ChachaPolyBoringsslV2 (wordsAt lib frame CtxOk bytesIn argPre argPost aadPre aadPost iovecsPre
  arraysPre VecG outRegions)

/-- Contract of the static `chacha20_poly1305_openv_detached(key, iovecs, nonce, in_tag, aadvecs, tag_len)`
with a frame of `fr` bytes, ghost `((key, roK, tl, g, o), (tb, eb, tagIn))`, the arguments as in
`glueOpenvSpec`: what the call is given besides the library state, its frame included, lies below `2^48`;
the library state does not have to. -/
def glueOpenvStateSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec ((List (BitVec 8) × Bool × Nat × VecG × TlBlocks) × Bool × List (BitVec 8) × Bool) :=
  Spec.allowOomWhen
  { pre := fun ((key, roK, tl, g, o), tb, eb, tagIn) s0 =>
      let t := if tb then g.tagBuf.length else 0
      let rs := match g.vs with
        | [v] => [(v.out, v.o.length + t + eb.length)]
        | _ => outRegions g.vs
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      UserSpace.within (
        ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
          (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
          (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
          (tb = true → tagIn = false ∧ g.roT = false ∧
            ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length) ∧
          (tagIn = true → ∃ v, g.vs = [v]) ∧
          (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData env.pl d).length →
            UserSpace.Range (env.pl.ρ d.sym) (lib.patchedData env.pl d).length) ∧
          UserSpace.Range (env.pl.ρ "OPENSSL_memory_alloc") 8 ∧
          UserSpace.Range (env.pl.ρ "OPENSSL_memory_free") 8⌝ ∗
        bytesIn roK (s0.readReg64 .x0) key ∗
        (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
          arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
        iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
        argPre (if tagIn then .inside else .own g.roT) s0 rs (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗ frame s0 fr) ∗
      libState Rep env o (allocLog s0.trace)
    post := fun ((key, roK, tl, g, o), tb, eb, tagIn) s0 sf =>
      let t := if tb then g.tagBuf.length else 0
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      bytesIn roK (s0.readReg64 .x0) key ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
      argPost (if tagIn then .inside else .own g.roT) (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
      frame s0 fr ∗ iovecsAny g.vs ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun ((_, _, _, _, o), _) s0 _ => NoRoom env s0 o.missing)

/-- Contract of the method `aead_xchacha20_poly1305_openv_detached(ctx, iovecs, nonce, in_tag, aadvecs)`
with a frame of `fr` bytes, ghost `((c, key, tl, roC, g, o), (tb, eb, tagIn))`, the arguments as in
`xOpenvLeafSpec`: what the call is given besides the library state, its frame included, lies below `2^48`;
the library state does not have to. -/
def xOpenvStateSpec (fr : Nat) (Rep : LibRep) (_cpu : V2.Cpu) (env : LibEnv) :
    Spec ((List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG × TlBlocks) × Bool × List (BitVec 8) × Bool) :=
  Spec.allowOomWhen
  { pre := fun ((c, key, tl, roC, g, o), tb, eb, tagIn) s0 =>
      let t := if tb then g.tagBuf.length else 0
      let rs := match g.vs with
        | [v] => [(v.out, v.o.length + t + eb.length)]
        | _ => outRegions g.vs
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      UserSpace.within (
        ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
          (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
          (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
          (tb = true → tagIn = false ∧ g.roT = false ∧
            ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length) ∧
          (tagIn = true → ∃ v, g.vs = [v]) ∧
          (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData env.pl d).length →
            UserSpace.Range (env.pl.ρ d.sym) (lib.patchedData env.pl d).length) ∧
          UserSpace.Range (env.pl.ρ "OPENSSL_memory_alloc") 8 ∧
          UserSpace.Range (env.pl.ρ "OPENSSL_memory_free") 8⌝ ∗
        bytesIn roC (s0.readReg64 .x0) c ∗
        (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
        iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
        argPre (if tagIn then .inside else .own g.roT) s0 rs (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗ frame s0 fr) ∗
      libState Rep env o (allocLog s0.trace)
    post := fun ((c, _, _, roC, g, o), tb, eb, tagIn) s0 sf =>
      let t := if tb then g.tagBuf.length else 0
      let ea := match g.vs with
        | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
        | _ => 0#64
      bytesIn roC (s0.readReg64 .x0) c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
      argPost (if tagIn then .inside else .own g.roT) (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
      frame s0 fr ∗ iovecsAny g.vs ∗ libAfter Rep env .grow o [] [] s0 sf }
  (fun ((_, _, _, _, _, o), _) s0 _ => NoRoom env s0 o.missing)

end AeadNoLeaksBoringssl



-- Prove2me | Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2
-- name    : ChachaPolyBoringssl_PolyRepV2
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T16:10:40.448697+00:00
-- url     : https://prove2.me/theorems/88d4121a-7517-5db9-9aaa-2bd43055b399
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — a representation predicate for the Poly1305 state, and the block routine's contract, second edition
-- statement:
--   Two definitions for proving `ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305_v2`, a statement of the second edition of the mission "BoringSSL ChaCha20-Poly1305 EVP_AEAD API on AArch64" (BoringSSL commit `18d1ab4f`, library `ChachaPolyBoringssl.bsslAeadLib`).
--
--   `ChachaPolyBoringsslV2.bsslPolyRep a st key m` (a `ChachaPolyBoringsslV2.PolyRep`) holds under the following definitions. $S$ is the bytes of the 512-byte buffer $st$ from offset $(64 - a \bmod 64) \bmod 64$; that is the first 64-byte-aligned address of a buffer at address $a$, where `poly1305_aligned_state` places `struct poly1305_state_st`. $R$ is the RFC 8439 clamp of the first 16 key bytes, read little-endian. $k = 16\lfloor |m|/16 \rfloor$. The conditions are:
--   - $|st| = 512$ and $|key| = 32$;
--   - the first 56 bytes of $S$ satisfy `Poly1305Boringssl.StateOk`: the limbs $r_i$ are within the clamp masks, $s_i = 5 r_i$, and the accumulator limbs are bounded;
--   - the radix-$2^{26}$ value of the limbs $r_0, \dots, r_4$ is $R$;
--   - the 64-bit little-endian word at offset 72 of $S$ (`buf_used`) is $|m| \bmod 16$, and the first $|m| \bmod 16$ bytes at offset 56 (`buf`) are the last $|m| \bmod 16$ bytes of $m$;
--   - the 16 bytes at offset 80 (`key`) are the last 16 bytes of $key$;
--   - the radix-$2^{26}$ value of the accumulator limbs $h_0, \dots, h_4$ is congruent modulo $2^{130} - 5$ to `Poly1305Boringssl.accumulate R 0` (RFC 8439's loop) run on the first $k$ bytes of $m$.
--
--   This is the predicate `Poly1305BoringsslV2.Rep` of the bundle `Poly1305BoringsslV2_Rep`, restated for this library. The definitions are those of the first-edition bundle `ChachaPolyBoringssl_PolyRep`, stated over the second edition's bundle `ChachaPolyBoringssl_AeadSpecV2`.
--
--   `ChachaPolyBoringsslV2.polyBlocksSpec` is a contract of the internal block routine `poly1305_update(state, in, len)`. Its ghost value is $(ro, st, msg)$.
--   - **Before:** `x0` points to the 56 owned bytes $st$ of the state's limbs, with `StateOk` $st$. `x1` points to the bytes $msg$, owned when $ro$ is false and read-only when $ro$ is true (`bytesIn`). `x2` $= |msg|$, any length. The caller lends the 4144 bytes below the stack pointer: the routine's own 48-byte frame and the 4096 bytes of its call to the `memset` hook.
--   - **After:** `x0` points to 56 bytes $st'$ with `StateOk` $st'$ and the same first 36 bytes. Its accumulator satisfies `limbVal (hLimb st')` $\equiv$ `accumulate (limbVal (rLimb st)) (limbVal (hLimb st)) msg` $\pmod{2^{130} - 5}$. The bytes $msg$ and the stack are handed back.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc (struct poly1305_state_st, poly1305_aligned_state, CRYPTO_poly1305_init/_update/_finish, poly1305_update), in the AArch64 ChaCha20-Poly1305 library: a representation predicate for poly1305_state and the block routine's contract

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_6f.hex_a5.Def_Poly1305Boringssl_Spec

/-!
# A representation predicate for BoringSSL's Poly1305 state, and the block routine's contract

For the AArch64 build of BoringSSL's `crypto/poly1305/poly1305.cc` inside the ChaCha20-Poly1305
library `ChachaPolyBoringssl.bsslAeadLib`.

`bsslPolyRep a st key m` describes the 512-byte `poly1305_state` buffer `st` at address `a` after
`CRYPTO_poly1305_init` with `key` and `CRYPTO_poly1305_update` calls on the bytes `m`: the
`struct poly1305_state_st` at the first 64-byte-aligned address of the buffer
(`poly1305_aligned_state`) holds the limbs `r`, `s`, `h` (offsets 0-55), the buffer `buf`
(56-71), `buf_used` (72-79, a 64-bit word) and the last 16 key bytes (80-95).

`polyBlocksSpec` is a contract of the internal block routine `poly1305_update(state, in, len)`.
-/

namespace ChachaPolyBoringsslV2

open Arm64 Arm64.Obj ChachaPolyBoringssl

/-- The representation predicate: with `S` the bytes of `st` from the first 64-byte-aligned
address `a + ((64 - a mod 64) mod 64)`, `R` the clamped `r` of the key and `k` the length of the
whole 16-byte blocks of `m`: `st` has 512 bytes and `key` 32; the first 56 bytes of `S` satisfy
`StateOk`; the `r` limbs have the value `R`; `buf_used` is `|m| mod 16` and `buf` begins with the
last `|m| mod 16` bytes of `m`; the key field holds the last 16 key bytes; and the accumulator
limbs are congruent modulo `2^130 - 5` to RFC 8439's loop run on the whole blocks of `m`. -/
def bsslPolyRep : PolyRep := fun a st key m =>
  let S := st.drop ((64 - a.toNat % 64) % 64)
  let R := Poly1305Boringssl.clamp (Poly1305Boringssl.leBytesToNum (key.take 16))
  let k := m.length / 16 * 16
  st.length = 512 ∧ key.length = 32 ∧
    Poly1305Boringssl.StateOk (S.take 56) ∧
    Poly1305Boringssl.limbVal (Poly1305Boringssl.rLimb S) = R ∧
    Poly1305Boringssl.leBytesToNum ((S.drop 72).take 8) = m.length % 16 ∧
    (S.drop 56).take (m.length % 16) = m.drop k ∧
    (S.drop 80).take 16 = key.drop 16 ∧
    Poly1305Boringssl.limbVal (Poly1305Boringssl.hLimb S) % Poly1305Boringssl.p1305 =
      Poly1305Boringssl.accumulate R 0 (m.take k) % Poly1305Boringssl.p1305

/-- Contract of the block routine `poly1305_update(state, in, len)`, ghost `(ro, st, msg)`: entered
with `x0 = state` owning the 56 state bytes `st` with `StateOk st`, `x1 = in` with the bytes `msg`
(owned if `ro` is false, read-only if true), `x2 = msg.length`, and `4144` bytes of stack below
`sp`, it returns with new state bytes `st'` that satisfy `StateOk`, keep the first 36 bytes, and
whose accumulator is congruent modulo `2^130 - 5` to `accumulate` run on `msg`; `msg` and the
stack are handed back. -/
def polyBlocksSpec : Spec (Bool × List (BitVec 8) × List (BitVec 8)) where
  pre x s0 :=
    match x with
    | (ro, st, msg) =>
      ⌜Poly1305Boringssl.StateOk st ∧ (s0.readReg64 Reg.x2).toNat = msg.length⌝ ∗
        (s0.readReg64 Reg.x0 ↦ₛ st) ∗ bytesIn ro (s0.readReg64 Reg.x1) msg ∗ stackFrame s0 4144
  post x s0 sf :=
    match x with
    | (ro, st, msg) =>
      (∃∗ st' : List (BitVec 8), (s0.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜Poly1305Boringssl.StateOk st' ∧ st'.take 36 = st.take 36 ∧
            Poly1305Boringssl.limbVal (Poly1305Boringssl.hLimb st') % Poly1305Boringssl.p1305 =
              Poly1305Boringssl.accumulate (Poly1305Boringssl.limbVal (Poly1305Boringssl.rLimb st))
                (Poly1305Boringssl.limbVal (Poly1305Boringssl.hLimb st)) msg %
                Poly1305Boringssl.p1305⌝) ∗
        bytesIn ro (s0.readReg64 Reg.x1) msg ∗ stackFrame sf 4144

end ChachaPolyBoringsslV2



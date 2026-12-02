-- Prove2me | Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep
-- name    : Poly1305BoringsslV2_Rep
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T09:36:03.92052+00:00
-- url     : https://prove2.me/theorems/2c650a73-41a0-5024-9780-97f17646107d
-- title:
--   BoringSSL Poly1305 (18d1ab4f) on AArch64 — a representation predicate for the state, and the block routine's contract with an owned message
-- statement:
--   Two definitions for proving the goal of the mission "BoringSSL Poly1305 on AArch64" (second edition, BoringSSL commit `18d1ab4f`), `Poly1305BoringsslV2.subroutineOk_init_update_finish`.
--
--   `Poly1305BoringsslV2.Rep a st key m` (a `Poly1305Boringssl.StateRep`) holds when, with $S$ the bytes of the 512-byte buffer $st$ from offset $(64 - a \bmod 64) \bmod 64$ (the first 64-byte-aligned address of a buffer at address $a$, where `poly1305_aligned_state` places `struct poly1305_state_st`), $R$ the RFC 8439 clamp of the first 16 key bytes read little-endian, and $k = 16\lfloor |m|/16 \rfloor$:
--   - $|st| = 512$ and $|key| = 32$;
--   - the first 56 bytes of $S$ satisfy `Poly1305Boringssl.StateOk` (limbs $r_i$ within the clamp masks, $s_i = 5 r_i$, accumulator limbs bounded);
--   - the radix-$2^{26}$ value of the limbs $r_0, \dots, r_4$ is $R$;
--   - the 64-bit little-endian word at offset 72 of $S$ (`buf_used`) is $|m| \bmod 16$, and the first $|m| \bmod 16$ bytes at offset 56 (`buf`) are the last $|m| \bmod 16$ bytes of $m$;
--   - the 16 bytes at offset 80 (`key`) are the last 16 bytes of $key$;
--   - the radix-$2^{26}$ value of the accumulator limbs $h_0, \dots, h_4$ is congruent modulo $2^{130} - 5$ to `Poly1305Boringssl.accumulate R 0` (RFC 8439's loop) run on the first $k$ bytes of $m$.
--
--   `Poly1305BoringsslV2.blocksSpecRw` is the contract `Poly1305Boringssl.blocksSpec` of the internal block routine with the message bytes at `x1` owned read-write (`↦ₛ`) rather than read-only (`↦ᵣ`), and handed back unchanged. The exported functions call the block routine on the state's own `buf`, which they own read-write and must hand back read-write.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc (struct poly1305_state_st, poly1305_aligned_state, CRYPTO_poly1305_init/_update/_finish, poly1305_update): a representation predicate for poly1305_state and the block routine's contract with an owned message

import Definitions.hex_2d.hex_a3.Def_Poly1305BoringsslV2_Spec

/-!
# A representation predicate for BoringSSL's Poly1305 state, and the block routine with an owned message

`Rep a st key m` describes the 512-byte `poly1305_state` buffer `st` at address `a` after
`CRYPTO_poly1305_init` with `key` and `CRYPTO_poly1305_update` calls on the bytes `m`: the
`struct poly1305_state_st` at the first 64-byte-aligned address of the buffer
(`poly1305_aligned_state`, poly1305.cc) holds the limbs `r`, `s`, `h` (offsets 0-55), the buffer
`buf` (56-71), `buf_used` (72-79, a 64-bit word) and the last 16 key bytes (80-95).

`blocksSpecRw` is `Poly1305Boringssl.blocksSpec` with the message bytes owned read-write
(`↦ₛ`) instead of read-only, and handed back unchanged.
-/

namespace Poly1305BoringsslV2

open Arm64

/-- The representation predicate: with `S` the bytes of `st` from the first 64-byte-aligned
address `a + ((64 - a mod 64) mod 64)`, `R` the clamped `r` of the key and `k` the length of the
whole 16-byte blocks of `m`: `st` has 512 bytes and `key` 32; the first 56 bytes of `S` satisfy
`StateOk`; the `r` limbs have the value `R`; `buf_used` is `|m| mod 16` and `buf` begins with the
last `|m| mod 16` bytes of `m`; the key field holds the last 16 key bytes; and the accumulator
limbs are congruent modulo `2^130 - 5` to RFC 8439's loop run on the whole blocks of `m`. -/
def Rep : Poly1305Boringssl.StateRep := fun a st key m =>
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

/-- `Poly1305Boringssl.blocksSpec` with the message owned: entered with `x0 = state` owning the
56 state bytes `st` with `StateOk st`, `x1 = in` owning the message bytes `m`, `x2 = m.length` and a
16-byte stack frame below `sp`, it returns with new state bytes `st'` that satisfy `StateOk`, keep
the first 36 bytes, and whose accumulator is congruent modulo `2^130 - 5` to `accumulate` run on
`m`; the bytes `m` are handed back unchanged. -/
def blocksSpecRw : Spec (List (BitVec 8) × List (BitVec 8)) where
  pre x s0 :=
    match x with
    | (st, m) =>
      ⌜Poly1305Boringssl.StateOk st ∧ (s0.readReg64 Reg.x2).toNat = m.length⌝ ∗
        (s0.readReg64 Reg.x0 ↦ₛ st) ∗ (s0.readReg64 Reg.x1 ↦ₛ m) ∗ stackFrame s0 16
  post x s0 sf :=
    match x with
    | (st, m) =>
      (∃∗ st' : List (BitVec 8), (s0.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜Poly1305Boringssl.StateOk st' ∧ st'.take 36 = st.take 36 ∧
            Poly1305Boringssl.limbVal (Poly1305Boringssl.hLimb st') % Poly1305Boringssl.p1305 =
              Poly1305Boringssl.accumulate (Poly1305Boringssl.limbVal (Poly1305Boringssl.rLimb st))
                (Poly1305Boringssl.limbVal (Poly1305Boringssl.hLimb st)) m % Poly1305Boringssl.p1305⌝) ∗
        (s0.readReg64 Reg.x1 ↦ₛ m) ∗ stackFrame sf 16

end Poly1305BoringsslV2



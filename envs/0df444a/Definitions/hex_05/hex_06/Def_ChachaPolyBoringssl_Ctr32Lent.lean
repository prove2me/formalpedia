-- Prove2me | Definitions.hex_05.hex_06.Def_ChachaPolyBoringssl_Ctr32Lent
-- name    : ChachaPolyBoringssl_Ctr32Lent
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T17:02:51.360611+00:00
-- url     : https://prove2.me/theorems/05064996-8e06-5109-8c77-e625128456c6
-- title:
--   The ChaCha20 counter-mode kernels with a key region lent by the caller
-- statement:
--   One contract, `ctr32LentSpec fr minLen`, for the assembly functions `ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon(out, in, in_len, key, counter)` of `chacha-armv8.pl`: `ctr32Spec` of bundle `ChachaPolyBoringssl_AeadSpecV2` with one more region. Its ghost `ChachaLentG` is a `ChachaG` (the buffers, the key, the counter, the nonce, where the key lies) together with a lent region: `lent` bytes at `lentAt`, owned or read-only (`roL`), which the call owns and gives back unchanged. A key lying inside memory (`keyIn`) may lie in the data buffers (`ChachaG.keyRegions`) or in the lent region (`ChachaLentG.keyRegions`). With an empty lent region the contract is `ctr32Spec`.
--
--   The kernels read the key into registers before they store anything, so where the caller keeps it does not matter. `CRYPTO_chacha_20` relies on that: on a counter wrap it calls the kernel once per chunk, and an aligned key lying inside its input may extend past the chunk a call processes; the caller lends the rest of its input for that call. `crypto/chacha/chacha.cc`, lines 130–133: “The assembly functions do not have defined overflow behavior. While overflow is almost always a bug in the caller, we prefer our functions to behave the same across platforms, so divide into multiple calls to avoid this case.”
--
--   The contract follows the kernels' header comment, `crypto/chacha/internal.h`, lines 87–95: “ChaCha20_ctr32_nohw encrypts `in_len` bytes from `in` and writes the result to `out`. If `in` and `out` alias, they must be equal. `in_len` may not be zero. `counter[0]` is the initial 32-bit block counter, and the remainder is the 96-bit nonce. If the counter overflows, the output is undefined. The function will produce output, but the output may vary by machine and may not be self-consistent. (On some architectures, the assembly implements a mix of 64-bit and 32-bit counters.)”
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/asm/chacha-armv8.pl (ChaCha20_ctr32_nohw, ChaCha20_ctr32_neon) and crypto/chacha/chacha.cc (CRYPTO_chacha_20 and its ChaCha20_ctr32 dispatch)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

/-!
# The ChaCha20 counter-mode kernels with a lent key region

`ChaCha20_ctr32_nohw` and `ChaCha20_ctr32_neon` (`chacha-armv8.pl`) read the 32-byte key into
registers before they store anything. A caller may therefore keep the key in memory the kernel does not
otherwise touch, lent to the call read-only or owned and given back unchanged. `CRYPTO_chacha_20`
(`chacha.cc`) does so: on a counter wrap it calls the kernel once per chunk, and an aligned key lying
inside its input may extend past the chunk a call processes.

`ctr32LentSpec` is `ctr32Spec` (bundle `ChachaPolyBoringssl_AeadSpecV2`) with one more region `lent`:
owned by the call (owned or read-only) and given back unchanged, and a key lying inside the data
buffers (`ChachaG.keyIn`) may also lie inside it. With an empty lent region it is `ctr32Spec`.
-/

namespace ChachaPolyBoringsslV2

open Arm64 Arm64.Obj ChachaPolyBoringssl

/-- Ghost of `ctr32LentSpec`: the ghost of `ctr32Spec`, and a region at `lentAt` holding `lent`,
read-only (`roL`) or owned, that the caller lends to the call. -/
structure ChachaLentG where
  g : ChachaG
  lentAt : BitVec 64
  lent : List (BitVec 8)
  roL : Bool

/-- Where the kernel reads a key lying inside memory (`keyIn`): the data buffers (`ChachaG.keyRegions`)
or the lent region. -/
def ChachaLentG.keyRegions (h : ChachaLentG) : List (BitVec 64 × Nat) :=
  h.g.keyRegions ++ [(h.lentAt, h.lent.length)]

/-- Contract of `ChaCha20_ctr32_nohw` / `ChaCha20_ctr32_neon(out, in, in_len, key, counter)` with a stack
frame of `fr` bytes and a lent key region, ghost `h`: as `ctr32Spec` for `h.g`, and in addition the
bytes `h.lent` at `h.lentAt`, owned or read-only, given back unchanged; a key lying inside memory
(`keyIn`) may lie in the data buffers or in the lent region. It returns with
`chacha20_encrypt(key, ctr, nonce, in)` at `out`, the key as on entry. -/
def ctr32LentSpec (fr minLen : Nat) : Spec ChachaLentG where
  pre h s0 :=
    let g := h.g
    ⌜g.io.NoAlias ∧ g.key.length = 32 ∧ g.nonce.length = 12 ∧ g.io.o.length = g.io.x.length ∧
        (s0.readReg64 .x2).toNat = g.io.x.length ∧ minLen ≤ g.io.x.length ∧ 0 < g.io.x.length ∧
        g.ctr.toNat + (g.io.x.length + 63) / 64 ≤ 2 ^ 32 ∧
        g.io.inp = s0.readReg64 .x1 ∧ g.io.out = s0.readReg64 .x0⌝ ∗
      g.io.pre ∗ argPre (if g.keyIn then .inside else .own g.roK) s0 h.keyRegions (s0.readReg64 .x3) g.key ∗
      bytesIn h.roL h.lentAt h.lent ∗
      bytesIn g.roC (s0.readReg64 .x4) (leN 4 g.ctr.toNat ++ g.nonce) ∗ frame s0 fr
  post h s0 _ :=
    let g := h.g
    g.io.post (chacha20Encrypt g.key g.ctr g.nonce g.io.x) ∗ g.keyPost (s0.readReg64 .x3) ∗
      bytesIn h.roL h.lentAt h.lent ∗
      bytesIn g.roC (s0.readReg64 .x4) (leN 4 g.ctr.toNat ++ g.nonce) ∗ frame s0 fr

end ChachaPolyBoringsslV2



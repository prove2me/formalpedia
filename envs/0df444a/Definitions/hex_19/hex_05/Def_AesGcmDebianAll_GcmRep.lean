-- Prove2me | Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
-- name    : AesGcmDebianAll_GcmRep
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:36.474387+00:00
-- url     : https://prove2.me/theorems/190589b0-e105-57bb-a7dc-1f350cb38f39
-- title:
--   The representation of GCM128_CONTEXT used for Debian's AArch64 gcm128.o, for every configuration
-- statement:
--   Definitions for the proof of the `CRYPTO_gcm128_*` contracts of bundle `AesGcmDebianAll_Spec`: which 448 bytes $cb$ of a `GCM128_CONTEXT` stand for a state $\langle key, iv, A, ct \rangle$ of a GCM computation, for a configuration `cfg` (an AES implementation and a GHASH implementation). Throughout, $H$ is the hash key `hashKey key`, $J_0$ is `preCounter key iv`, $C$ is $ct$ or the empty string, and $m$ is the little-endian 32-bit field `mres` at offset 376.
--
--   `gcmRepAll` (a `GcmRep`): the GHASH fields of the configuration hold (`GhashRep`): for `PMULL` GHASH, the 192 bytes at offset 96 are `htable H` and the 64-bit fields at offsets 360 and 368 are the addresses of `gcm_ghash_v8` and `gcm_gmult_v8` under the placement; for the 4-bit table GHASH, the 256 bytes at offset 96 are `htable4 H` and those fields are the addresses of `gcm_ghash_4bit` and `gcm_gmult_4bit`. The field at 384 is the address of the configuration's block function (`blockFn`: `aes_v8_encrypt` or `AES_encrypt`), and the field at 392 is the address of the `AES_KEY`. Without an IV the state has no ciphertext, and with an IV the condition `MsgRep` holds. The context address itself plays no role.
--
--   `MsgRep`: bytes 32–47 are the AES encryption of $J_0$; the 64-bit fields at 48 and 56 are $|A|$ and $|C|$; bytes 0–15 are `inc_32` applied $1 + \lceil |C|/16 \rceil$ times to $J_0$; when $|C|$ is not a multiple of 16, bytes 16–31 are the key stream block, the encryption of `inc_32` applied $\lceil |C|/16 \rceil$ times to $J_0$; $m < 32$, $m \equiv |C| \pmod{16}$, and $m = 0$ when $|C|$ is a multiple of 16. Before the first encryption or decryption call ($ct$ absent), the 32-bit field `ares` at 380 is $|A| \bmod 16$ and bytes 64–79 (`Xi`) are `aadXi H A`. Afterwards `ares` is $0$ and `Xi` together with the first $m$ bytes $Q$ of the buffer `Xn` (offset 400) stands for the GHASH of the zero-padded AAD followed by the ciphertext: for every byte string $t$ with $m + |t|$ a multiple of 16, continuing GHASH from `Xi` over $Q \mathbin{+\!\!+} t$ gives $\mathrm{GHASH}_H$ of $\mathrm{pad}_{16}(A) \mathbin{+\!\!+} C \mathbin{+\!\!+} t$.
--
--   `aadXi H A`: $\mathrm{GHASH}_H$ of the whole 16-byte blocks of $A$, XORed with the remaining bytes of $A$ padded with zeros to 16.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, crypto/modes/gcm128.c (GCM128_CONTEXT), compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

/-! # The representation of `GCM128_CONTEXT` for every configuration

The representation predicate witnessing `AesGcmDebianAll.GcmOk`: which 448 bytes of a
`GCM128_CONTEXT` stand for which state of a GCM computation (`gcm128.c`), for a configuration
`cfg : GcmCfg` (AES implementation and GHASH implementation). -/

namespace AesGcmDebianAll

open Arm64 Arm64.Obj AesGcmDebian Fips197 Sp80038D

/-- The 16 bytes of `Xi` (offset 64) while only AAD has been absorbed: GHASH over the whole blocks
of `A`, with the remaining bytes of `A` (zero-padded to 16) XORed in and not yet multiplied. -/
def aadXi (H : BitVec 128) (A : List (BitVec 8)) : List (BitVec 8) :=
  xorBytes (bytesOfBlock (ghashBytes H (A.take (16 * (A.length / 16)))))
    (A.drop (16 * (A.length / 16)) ++ List.replicate (16 - A.length % 16) 0)

/-- The part of the representation that depends on the message: the context bytes `cb` of a message
with key `key`, IV `iv`, AAD `A` and ciphertext `ct` (`none`: no encryption or decryption call
yet). -/
def MsgRep (cb key iv A : List (BitVec 8)) (ct : Option (List (BitVec 8))) : Prop :=
  let H := hashKey key
  let J := preCounter key iv
  let C := ct.getD []
  let m := uAt 4 cb 376
  (cb.drop 32).take 16 = Fips197.encrypt key (bytesOfBlock J) ∧
  uAt 8 cb 48 = A.length ∧
  uAt 8 cb 56 = C.length ∧
  cb.take 16 = bytesOfBlock (incN (1 + (C.length + 15) / 16) J) ∧
  (C.length % 16 ≠ 0 →
    (cb.drop 16).take 16 =
      Fips197.encrypt key (bytesOfBlock (incN ((C.length + 15) / 16) J))) ∧
  m < 32 ∧
  m % 16 = C.length % 16 ∧
  (C.length % 16 = 0 → m = 0) ∧
  match ct with
  | none => uAt 4 cb 380 = A.length % 16 ∧ (cb.drop 64).take 16 = aadXi H A
  | some C =>
    uAt 4 cb 380 = 0 ∧
    ∀ t : List (BitVec 8), (m + t.length) % 16 = 0 →
      ghashFrom H ((cb.drop 64).take 16) ((cb.drop 400).take m ++ t) =
        bytesOfBlock (ghashBytes H (zeroPad16 A ++ C ++ t))

/-- The `Htable` bytes (offset 96) and the GHASH function pointers `funcs.ghash` (360) and
`funcs.gmult` (368) of a context with hash key `H` for the GHASH implementation selected by `pmull`:
`htable H` and the addresses of `gcm_ghash_v8` and `gcm_gmult_v8`, or `htable4 H` and the addresses of
`gcm_ghash_4bit` and `gcm_gmult_4bit`. -/
def GhashRep (pl : Placement) (pmull : Bool) (H : BitVec 128) (cb : List (BitVec 8)) : Prop :=
  match pmull with
  | true =>
    (cb.drop 96).take 192 = htable H ∧
    uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat ∧
    uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_v8").toNat
  | false =>
    (cb.drop 96).take 256 = htable4 H ∧
    uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_4bit [libcrypto_lib_gcm128]").toNat ∧
    uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_4bit [libcrypto_lib_gcm128]").toNat

/-- The representation predicate of `GCM128_CONTEXT` for Debian's object code, for each
configuration: the GHASH fields of the configuration (`GhashRep`); `block` (384) is the address of
the configuration's block function (`blockFn`); `key` (392) is the address of the `AES_KEY`; and, once
an IV is set, `MsgRep`. Without an IV the state has no ciphertext. -/
def gcmRepAll : GcmRep := fun cfg pl ctx ks cb st =>
  let _ := ctx
  GhashRep pl cfg.pmull (hashKey st.key) cb ∧
  uAt 8 cb 384 = (opensslDebianAesGcmAllLib.fnAddr pl (blockFn cfg.impl)).toNat ∧
  uAt 8 cb 392 = ks.toNat ∧
  match st.iv with
  | none => st.ct = none
  | some iv => MsgRep cb st.key iv st.aad st.ct

end AesGcmDebianAll



-- Prove2me | Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep
-- name    : AesGcmDebian_GcmRep
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-28T21:06:51.326702+00:00
-- url     : https://prove2.me/theorems/4a3df485-27b9-4daa-9555-64fc34864b75
-- title:
--   The representation of GCM128_CONTEXT used for Debian's AArch64 gcm128.o
-- statement:
--   Definitions for the proof of the `CRYPTO_gcm128_*` contracts of bundle `AesGcmDebian_Spec`: which 448 bytes $cb$ of a `GCM128_CONTEXT` stand for a state $\langle key, iv, A, ct \rangle$ of a GCM computation. Throughout, $H$ is the hash key `hashKey key`, $J_0$ is `preCounter key iv`, $C$ is $ct$ or the empty string, and $m$ is the little-endian 32-bit field `mres` at offset 376.
--
--   `gcmRep` (a `GcmRep`): the 192 bytes at offset 96 are `htable H`; the 64-bit fields at offsets 360, 368 and 384 are the addresses of `gcm_ghash_v8`, `gcm_gmult_v8` and `aes_v8_encrypt` under the placement, and the field at 392 is the address of the `AES_KEY`; without an IV the state has no ciphertext, and with an IV the condition `MsgRep` holds. The context address itself plays no role.
--
--   `MsgRep`: bytes 32–47 are the AES encryption of $J_0$; the 64-bit fields at 48 and 56 are $|A|$ and $|C|$; bytes 0–15 are `inc_32` applied $1 + \lceil |C|/16 \rceil$ times to $J_0$; when $|C|$ is not a multiple of 16, bytes 16–31 are the key stream block, the encryption of `inc_32` applied $\lceil |C|/16 \rceil$ times to $J_0$; $m < 32$, $m \equiv |C| \pmod{16}$, and $m = 0$ when $|C|$ is a multiple of 16. Before the first encryption or decryption call ($ct$ absent), the 32-bit field `ares` at 380 is $|A| \bmod 16$ and bytes 64–79 (`Xi`) are `aadXi H A`. Afterwards `ares` is $0$ and `Xi` together with the first $m$ bytes $Q$ of the buffer `Xn` (offset 400) stands for the GHASH of the zero-padded AAD followed by the ciphertext: for every byte string $t$ with $m + |t|$ a multiple of 16, continuing GHASH from `Xi` over $Q \mathbin{+\!\!+} t$ gives $\mathrm{GHASH}_H$ of $\mathrm{pad}_{16}(A) \mathbin{+\!\!+} C \mathbin{+\!\!+} t$.
--
--   `aadXi H A`: $\mathrm{GHASH}_H$ of the whole 16-byte blocks of $A$, XORed with the remaining bytes of $A$ padded with zeros to 16.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, crypto/modes/gcm128.c (GCM128_CONTEXT), compiled object libcrypto-lib-gcm128.o

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

/-! # The representation of `GCM128_CONTEXT`

The representation predicate witnessing `AesGcmDebian.GcmOk`: which 448 bytes of a
`GCM128_CONTEXT` stand for which state of a GCM computation (`gcm128.c`). -/

namespace AesGcmDebian

open Arm64 Arm64.Obj Fips197 Sp80038D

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

/-- The representation predicate of `GCM128_CONTEXT` for Debian's object code with the ARMv8
routines: `Htable` (offset 96) begins with `htable H` for `H` the hash key; `funcs.ghash` (360),
`funcs.gmult` (368) and `block` (384) are the addresses of `gcm_ghash_v8`, `gcm_gmult_v8` and
`aes_v8_encrypt`; `key` (392) is the address of the `AES_KEY`; and, once an IV is set, `MsgRep`.
Without an IV the state has no ciphertext. -/
def gcmRep : GcmRep := fun pl ctx ks cb st =>
  let _ := ctx
  (cb.drop 96).take 192 = htable (hashKey st.key) ∧
  uAt 8 cb 360 = (opensslDebianAesGcmLib.fnAddr pl "gcm_ghash_v8").toNat ∧
  uAt 8 cb 368 = (opensslDebianAesGcmLib.fnAddr pl "gcm_gmult_v8").toNat ∧
  uAt 8 cb 384 = (opensslDebianAesGcmLib.fnAddr pl "aes_v8_encrypt").toNat ∧
  uAt 8 cb 392 = ks.toNat ∧
  match st.iv with
  | none => st.ct = none
  | some iv => MsgRep cb st.key iv st.aad st.ct

end AesGcmDebian



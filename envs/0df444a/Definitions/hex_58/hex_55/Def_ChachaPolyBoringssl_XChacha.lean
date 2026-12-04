-- Prove2me | Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
-- name    : ChachaPolyBoringssl_XChacha
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T00:31:20.578257+00:00
-- url     : https://prove2.me/theorems/58552bac-2302-5975-ade1-4674540da1e1
-- title:
--   draft-irtf-cfrg-xchacha-03 — HChaCha20 and AEAD_XChaCha20_Poly1305
-- statement:
--   Executable definitions of draft-irtf-cfrg-xchacha-03 (Arciszewski, 2020), §2.2–2.3, on top of the RFC 8439 bundle `ChachaPolyBoringssl_Rfc8439`.
--   - `hchacha20 key nonce` (§2.2, pp. 4–5): “HChaCha20 is initialized the same way as the ChaCha cipher, except that HChaCha20 uses a 128-bit nonce and has no counter. Instead, the block counter is replaced by the first 32 bits of the nonce.”, “After initialization, proceed through the ChaCha rounds as usual.”, “Once the 20 ChaCha rounds have been completed, the first 128 bits and last 128 bits of the ChaCha state (both little-endian) are concatenated, and this 256-bit subkey is returned.” Here: the ChaCha state set up from the key and the 16-byte nonce, twenty rounds without the final addition of the initial state, and words 0–3 and 12–15 serialized little-endian: 32 bytes.
--   - `xSubkey key nonce` $=$ `hchacha20 key (nonce[0..16))`; `xNonce nonce` $=$ four zero bytes followed by `nonce[16..24)`; `xaeadEncrypt key nonce aad p` $=$ `aeadEncrypt (xSubkey key nonce) (xNonce nonce) aad p`, and `xaeadDecrypt` likewise with `aeadDecrypt`. §2 (p. 3): “XChaCha20-Poly1305 is a variant of the ChaCha20-Poly1305 AEAD construction as defined in [RFC8439] that uses a 192-bit nonce instead of a 96-bit nonce.”, “Calculate a subkey from the first 16 bytes of the nonce and the key, using HChaCha20 (Section 2.2).”, “Use the subkey and remaining 8 bytes of the nonce (prefixed with 4 NUL bytes) with AEAD_CHACHA20_POLY1305 from [RFC8439] as normal.”
--
--   As in the RFC bundle, no length is checked here; the contracts fix them (32-byte keys, 24-byte nonces). The draft's HChaCha20 and AEAD test vectors are part of the milestone `test_vectors`.
-- source:
--   S. Arciszewski, XChaCha: eXtended-nonce ChaCha and AEAD_XChaCha20_Poly1305, draft-irtf-cfrg-xchacha-03, January 2020 (https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-xchacha-03), §2.2 (HChaCha20) and §2.3 (XChaCha20, AEAD_XChaCha20_Poly1305)

import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439

/-!
# HChaCha20 and AEAD_XChaCha20_Poly1305

S. Arciszewski, *XChaCha: eXtended-nonce ChaCha and AEAD_XChaCha20_Poly1305*,
draft-irtf-cfrg-xchacha-03 (2020): HChaCha20 (§2.2) and AEAD_XChaCha20_Poly1305 (§2, §2.3), built
on RFC 8439's ChaCha20 and AEAD (`ChachaPolyBoringssl.aeadEncrypt`).
-/

namespace ChachaPolyBoringssl

/-- HChaCha20 (§2.2) of a 32-byte key and a 16-byte nonce: the ChaCha state with the block counter
and nonce words replaced by the nonce's four little-endian words, 20 rounds (ten `inner_block`s,
with no final addition), and the first and last 128 bits of the state, little-endian: 32 bytes. -/
def hchacha20 (key nonce : List (BitVec 8)) : List (BitVec 8) :=
  let st0 := constants ++ leWords key 8 ++ leWords nonce 4
  let st := (List.range 10).foldl (fun st _ => innerBlock st) st0
  serialize (st.take 4 ++ st.drop 12)

/-- The subkey of XChaCha20 (§2, §2.3): HChaCha20 of the key and the first 16 bytes of the 24-byte
nonce. -/
def xSubkey (key nonce : List (BitVec 8)) : List (BitVec 8) :=
  hchacha20 key (nonce.take 16)

/-- The ChaCha20 nonce of XChaCha20 (§2, §2.3): four zero bytes followed by the remaining 8 bytes of
the 24-byte nonce. -/
def xNonce (nonce : List (BitVec 8)) : List (BitVec 8) :=
  List.replicate 4 0#8 ++ (nonce.drop 16).take 8

/-- AEAD_XChaCha20_Poly1305 encryption (§2): AEAD_CHACHA20_POLY1305 with the subkey and the
derived nonce. -/
def xaeadEncrypt (key nonce aad plaintext : List (BitVec 8)) :
    List (BitVec 8) × List (BitVec 8) :=
  aeadEncrypt (xSubkey key nonce) (xNonce nonce) aad plaintext

/-- AEAD_XChaCha20_Poly1305 decryption (§2): AEAD_CHACHA20_POLY1305 decryption with the subkey
and the derived nonce. -/
def xaeadDecrypt (key nonce aad ciphertext tag : List (BitVec 8)) : Option (List (BitVec 8)) :=
  aeadDecrypt (xSubkey key nonce) (xNonce nonce) aad ciphertext tag

end ChachaPolyBoringssl



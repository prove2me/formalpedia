-- Prove2me | Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
-- name    : ChachaPolyBoringssl_Rfc8439
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T00:25:59.19783+00:00
-- url     : https://prove2.me/theorems/392e54fc-3218-5a49-a09d-56a2653e161a
-- title:
--   RFC 8439 — ChaCha20, Poly1305 key generation and AEAD_CHACHA20_POLY1305
-- statement:
--   Executable definitions of RFC 8439 (Nir and Langley, 2018, [doi:10.17487/RFC8439](https://doi.org/10.17487/RFC8439)), §2.1–2.8, over byte lists (`List (BitVec 8)`) and 32-bit words (`BitVec 32`, addition modulo $2^{32}$); Poly1305 itself is `poly1305Mac` of the published bundle `Poly1305Boringssl_Rfc8439`.
--   - `quarterRound` (§2.1, p. 5): “The basic operation of the ChaCha algorithm is the quarter round. It operates on four 32-bit unsigned integers, denoted a, b, c, and d.” `qround` (§2.2, p. 6): “We will denote by QUARTERROUND(x, y, z, w) a quarter-round operation on the numbers at indices x, y, z, and w of the ChaCha state when viewed as a vector.” `innerBlock` (§2.3, p. 9): “ChaCha20 runs 20 rounds, alternating between "column rounds" and "diagonal rounds". Each round consists of four quarter-rounds”; `innerBlock` is one column round and one diagonal round.
--   - `initState key counter nonce` (§2.3, p. 8): “The ChaCha20 state is initialized as follows:”, “The first four words (0-3) are constants: 0x61707865, 0x3320646e, 0x79622d32, 0x6b206574.”, “The next eight words (4-11) are taken from the 256-bit key by reading the bytes in little-endian order, in 4-byte chunks.”, “Word 12 is a block counter.”, “Words 13-15 are a nonce, which MUST not be repeated for the same key. The 13th word is the first 32 bits of the input nonce taken as a little-endian integer, while the 15th word is the last 32 bits.” `chacha20Block` (p. 9): ten `innerBlock`s, then “we add the original input words to the output words, and serialize the result by sequencing the words one-by-one in little-endian order.”
--   - `chacha20Encrypt key counter nonce x` (§2.4, p. 11): “ChaCha20 successively calls the ChaCha20 block function, with the same key and nonce, and with successively increasing block counter parameters.”, “The ChaCha20 function then performs an XOR of this keystream with the plaintext.” Here block $j$ of $x$ is XORed with `chacha20Block key (counter + j) nonce`, the counter added modulo $2^{32}$, the last block truncated.
--   - `poly1305KeyGen key nonce` (§2.6, p. 19): “We take the first 256 bits of the serialized state, and use those as the one-time Poly1305 key”, the state being `chacha20Block key 0 nonce`.
--   - `pad16`, `numTo8LeBytes`, `macData aad c` $=$ aad $\Vert$ pad16(aad) $\Vert$ c $\Vert$ pad16(c) $\Vert$ |aad| $\Vert$ |c| (lengths as 8 little-endian bytes), as in the pseudocode of §2.8.1 and the prose of §2.8 (p. 21): “the Poly1305 function is called with the Poly1305 key calculated above, and a message constructed as a concatenation of the following:”, “padding1 -- the padding is up to 15 zero bytes, and it brings the total length so far to an integral multiple of 16.”, “The length of the additional data in octets (as a 64-bit little-endian integer).”, “The length of the ciphertext in octets (as a 64-bit little-endian integer).” `aeadTag key nonce aad c` $=$ `poly1305Mac (macData aad c) (poly1305KeyGen key nonce)`: “A 128-bit tag, which is the output of the Poly1305 function.”
--   - `aeadEncrypt key nonce aad p` $=$ (`chacha20Encrypt key 1 nonce p`, its tag) (§2.8, pp. 20–21): “The ChaCha20 and Poly1305 primitives are combined into an AEAD that takes a 256-bit key and 96-bit nonce as follows:”. `aeadDecrypt key nonce aad c tag` (p. 21): `some` of the decryption when `tag` equals the computed tag, else `none`: “The calculated tag is bitwise compared to the received tag. The message is authenticated if and only if the tags match.”
--
--   The definitions take the RFC's inputs as they come: nothing checks that a key has 32 bytes or a nonce 12 (missing bytes read as zero, extra ones are ignored), and the lengths in the MAC input are taken modulo $2^{64}$. Every use in the mission's contracts fixes the lengths (32-byte keys, 12-byte nonces). The test vectors of the RFC are a milestone (`test_vectors`).
-- source:
--   Y. Nir and A. Langley, ChaCha20 and Poly1305 for IETF Protocols, RFC 8439, June 2018 (https://doi.org/10.17487/RFC8439), §2.1-2.8 (the quarter round, the ChaCha20 block function and encryption, Poly1305 key generation, the AEAD construction)

import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439

/-!
# RFC 8439's ChaCha20 and AEAD_CHACHA20_POLY1305

Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439 (2018): the quarter
round (§2.1), the quarter round on the state (§2.2), the ChaCha20 block function (§2.3, §2.3.1), the
ChaCha20 encryption algorithm (§2.4, §2.4.1), Poly1305 key generation (§2.6, §2.6.1) and the AEAD
construction (§2.8, §2.8.1), on 32-bit words and lists of bytes. Poly1305 itself is
`Poly1305Boringssl.poly1305Mac` (§2.5.1).
-/

namespace ChachaPolyBoringssl

open Poly1305Boringssl

/-- The quarter round (§2.1) on `(a, b, c, d)`:
`a += b; d ^= a; d <<<= 16; c += d; b ^= c; b <<<= 12; a += b; d ^= a; d <<<= 8; c += d; b ^= c;
b <<<= 7`, with `+` modulo `2^32` and `<<<` a left rotation. -/
def quarterRound (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a := a + b; let d := (d ^^^ a).rotateLeft 16
  let c := c + d; let b := (b ^^^ c).rotateLeft 12
  let a := a + b; let d := (d ^^^ a).rotateLeft 8
  let c := c + d; let b := (b ^^^ c).rotateLeft 7
  (a, b, c, d)

/-- `QUARTERROUND(x, y, z, w)` (§2.2): the quarter round on the words at indices `x, y, z, w` of the
state `st` (16 words), the others left alone. -/
def qround (st : List (BitVec 32)) (x y z w : Nat) : List (BitVec 32) :=
  let (a, b, c, d) := quarterRound st[x]! st[y]! st[z]! st[w]!
  ((st.set x a).set y b |>.set z c).set w d

/-- `inner_block(state)` (§2.3.1): a column round and a diagonal round. -/
def innerBlock (st : List (BitVec 32)) : List (BitVec 32) :=
  let st := qround st 0 4 8 12
  let st := qround st 1 5 9 13
  let st := qround st 2 6 10 14
  let st := qround st 3 7 11 15
  let st := qround st 0 5 10 15
  let st := qround st 1 6 11 12
  let st := qround st 2 7 8 13
  qround st 3 4 9 14

/-- The 32-bit little-endian integer formed by the bytes `bs[4i .. 4i+3]`. -/
def leWord (bs : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  bs[4 * i + 3]!.append (bs[4 * i + 2]!.append (bs[4 * i + 1]!.append bs[4 * i]!))

/-- The words `0..n-1` of the bytes `bs`, each read little-endian. -/
def leWords (bs : List (BitVec 8)) (n : Nat) : List (BitVec 32) :=
  (List.range n).map (leWord bs)

/-- The four ChaCha constants (§2.3): `0x61707865, 0x3320646e, 0x79622d32, 0x6b206574`. -/
def constants : List (BitVec 32) := [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32]

/-- `serialize(state)`: the words one by one, each in little-endian order. -/
def serialize (st : List (BitVec 32)) : List (BitVec 8) :=
  st.flatMap fun w => (List.range 4).map fun i => w.extractLsb' (8 * i) 8

/-- The initial state `constants | key | counter | nonce` (§2.3): the key (32 bytes) as eight
little-endian words, the block counter, and the nonce (12 bytes) as three little-endian words. -/
def initState (key : List (BitVec 8)) (counter : BitVec 32) (nonce : List (BitVec 8)) :
    List (BitVec 32) :=
  constants ++ leWords key 8 ++ [counter] ++ leWords nonce 3

/-- `chacha20_block(key, counter, nonce)` (§2.3.1): ten iterations of `inner_block` on the initial
state, the initial state added word by word (modulo `2^32`), serialized: 64 bytes. -/
def chacha20Block (key : List (BitVec 8)) (counter : BitVec 32) (nonce : List (BitVec 8)) :
    List (BitVec 8) :=
  let st0 := initState key counter nonce
  let st := (List.range 10).foldl (fun st _ => innerBlock st) st0
  serialize (List.zipWith (· + ·) st st0)

/-- The bytes `xs` XORed with the first `xs.length` bytes of `ks`. -/
def xorBytes (xs ks : List (BitVec 8)) : List (BitVec 8) :=
  List.zipWith (· ^^^ ·) xs ks

/-- `chacha20_encrypt(key, counter, nonce, plaintext)` (§2.4.1): block `j` of the plaintext (64
bytes, the last one possibly shorter) XORed with `chacha20_block(key, counter+j, nonce)`, `+`
modulo `2^32`. -/
def chacha20Encrypt (key : List (BitVec 8)) (counter : BitVec 32) (nonce : List (BitVec 8))
    (plaintext : List (BitVec 8)) : List (BitVec 8) :=
  (List.range ((plaintext.length + 63) / 64)).flatMap fun j =>
    xorBytes ((plaintext.drop (64 * j)).take 64)
      (chacha20Block key (counter + BitVec.ofNat 32 j) nonce)

/-- `poly1305_key_gen(key, nonce)` (§2.6.1): the first 32 bytes of `chacha20_block(key, 0, nonce)`. -/
def poly1305KeyGen (key nonce : List (BitVec 8)) : List (BitVec 8) :=
  (chacha20Block key 0#32 nonce).take 32

/-- `pad16(x)` (§2.8.1): no bytes when `len(x)` is a multiple of 16, else `16 - len(x) % 16` zero
bytes. -/
def pad16 (x : List (BitVec 8)) : List (BitVec 8) :=
  if x.length % 16 = 0 then [] else List.replicate (16 - x.length % 16) 0#8

/-- `num_to_8_le_bytes(n)`: the 8 least significant bytes of `n`, little-endian. -/
def numTo8LeBytes (n : Nat) : List (BitVec 8) :=
  (List.range 8).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

/-- The Poly1305 message of the AEAD construction (§2.8, §2.8.1): `aad | pad16(aad) | ciphertext |
pad16(ciphertext) | num_to_8_le_bytes(aad.length) | num_to_8_le_bytes(ciphertext.length)`. -/
def macData (aad ciphertext : List (BitVec 8)) : List (BitVec 8) :=
  aad ++ pad16 aad ++ ciphertext ++ pad16 ciphertext ++ numTo8LeBytes aad.length ++
    numTo8LeBytes ciphertext.length

/-- The tag of AEAD_CHACHA20_POLY1305 for the key, the 96-bit nonce, the AAD and the ciphertext:
`poly1305_mac(mac_data, poly1305_key_gen(key, nonce))` (§2.8). -/
def aeadTag (key nonce aad ciphertext : List (BitVec 8)) : List (BitVec 8) :=
  poly1305Mac (macData aad ciphertext) (poly1305KeyGen key nonce)

/-- AEAD_CHACHA20_POLY1305 encryption (§2.8, `chacha20_aead_encrypt` of §2.8.1 with
`nonce = constant | iv` given whole): the ciphertext `chacha20_encrypt(key, 1, nonce, plaintext)`
and its tag. -/
def aeadEncrypt (key nonce aad plaintext : List (BitVec 8)) : List (BitVec 8) × List (BitVec 8) :=
  let ciphertext := chacha20Encrypt key 1#32 nonce plaintext
  (ciphertext, aeadTag key nonce aad ciphertext)

/-- AEAD_CHACHA20_POLY1305 decryption (§2.8): the tag is computed over the AAD and the ciphertext
and compared with the received `tag`; when they match, the plaintext
`chacha20_encrypt(key, 1, nonce, ciphertext)`, otherwise `none`. -/
def aeadDecrypt (key nonce aad ciphertext tag : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if aeadTag key nonce aad ciphertext = tag then some (chacha20Encrypt key 1#32 nonce ciphertext)
  else none

end ChachaPolyBoringssl



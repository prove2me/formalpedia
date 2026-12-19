-- Prove2me | Definitions.hex_b3.hex_2b.Def_JwsEd25519Verify
-- name    : JwsEd25519Verify
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:15:01.422372+00:00
-- url     : https://prove2.me/theorems/b32bad55-4676-5bd3-815b-ec61813ee05f
-- title:
--   Ed25519: scalar multiplication, signing and the cofactored and cofactorless verification equations (RFC 8032 sections 5.1.5 to 5.1.7)
-- statement:
--   `smul n P` is the $n$-fold sum $P+(P+(\dots+(P+(0,1))))$ of the affine Edwards law of `JwsEd25519Curve` (`smul 0 P = (0,1)`, `smul (n+1) P = add P (smul n P)`). The hash is a parameter $H$ from octet strings to naturals (the RFC reads a 64-octet SHA-512 digest as a little-endian integer); nothing is assumed about $H$.
--
--   `sign H s r M` is RFC 8032 §5.1.6 for secret scalar $s$ and nonce $r$ (the RFC derives them from hashes; here they are arbitrary naturals): with $A=[s]B$, $R=[r]B$ and $k=H(\mathrm{enc}(R)\,\|\,\mathrm{enc}(A)\,\|\,M)$ (Ed25519 has an empty `dom2` prefix) the signature is $\mathrm{enc}(R)$ followed by the 32-octet little-endian encoding of $S=(r+ks)\bmod L$.
--
--   `Verifies H pk M sig` is §5.1.7 with the cofactored equation: `sig` has 64 octets; its first 32 octets decode (§5.1.3) to a point $R$; `pk` decodes to a point $A$; the last 32 octets decode to $S$ with $S<L$ (§5.1.7 step 1); and $[8][S]B=[8]R+[8][k]A$ with $k=H(\text{first 32 octets of sig}\,\|\,pk\,\|\,M)$. `VerifiesStrict` is the same with $[S]B=R+[k]A$.
--
--   Not modelled: the hash function itself, the derivation of $s$ and $r$ from a seed, Ed25519ctx and Ed25519ph, and any security property.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, Table 1 (L, B), sections 5.1.5 (key generation), 5.1.6 (sign), 5.1.7 (verify)

import Mathlib
import Definitions.hex_7e.hex_a4.Def_JwsEd25519Curve

/-!
# Ed25519: scalar multiplication, signing and the verification equation (RFC 8032 sections 5.1.5 to 5.1.7)

This builds on the curve of `JwsEd25519Curve` (points `Fp × Fp`, the addition `add`, the neutral
point `zero` and the base point `B`) and on the encodings of `JwsEd25519Enc`.

`smul n P` is the `n`-fold sum `P + (P + (... + (P + zero)))`, defined by recursion on `n`
(`smul 0 P = zero`, `smul (n+1) P = add P (smul n P)`).

The hash `SHA-512` is not modelled: it is a parameter `H : List Byte → ℕ` that maps an octet string to
the integer it determines (the RFC reads the 64-octet digest as a little-endian integer); no
property of `H` is assumed.

`sign H s r M` is the signature of section 5.1.6 for the secret scalar `s` and the nonce `r`
(step 2 of the RFC derives `r` from a hash; here it is any natural number): with `A = [s]B` and
`R = [r]B`, `k = H (R || A || M)` where `R` and `A` are the 32-octet encodings (for plain Ed25519 the
`dom2` prefix is empty), the signature is the encoding of `R` followed by the 32-octet encoding of
`S = (r + k s) mod L`.

`Verifies H pk M sig` is section 5.1.7 with the cofactored group equation: `sig` has 64 octets, its
first half decodes (section 5.1.3) to a point `R`, the public key `pk` decodes to a point `A`, the second half
decodes to a scalar `S < L`, and `[8][S]B = [8]R + [8][k]A` with `k = H (R || A || M)` (the encodings
are the octet strings themselves).  `VerifiesStrict` is the same with the cofactorless equation
`[S]B = R + [k]A`.

Not modelled: the hash function, the key derivation from a 32-octet seed, the context and
prehash variants, the order of `B` (see the theorems) and any security statement.
-/

namespace JwsEd25519Verify

open JwsEd25519Enc JwsEd25519Curve

/-- The `n`-fold sum of a point with itself. -/
def smul : ℕ → Fp × Fp → Fp × Fp
  | 0, _ => zero
  | n + 1, P => add P (smul n P)

/-- The signature of section 5.1.6 for secret scalar `s`, nonce `r` and message `M`. -/
def sign (H : List Byte → ℕ) (s r : ℕ) (M : List Byte) : List Byte :=
  encode (smul r B) ++ encodeScalar ((r + H (encode (smul r B) ++ encode (smul s B) ++ M) * s) % L)

/-- Section 5.1.7 with the cofactored group equation `[8][S]B = [8]R + [8][k]A`. -/
def Verifies (H : List Byte → ℕ) (pk M sig : List Byte) : Prop :=
  ∃ R A S, sig.length = 64 ∧ decodePoint (sig.take 32) = some R ∧ decodePoint pk = some A ∧
    decodeScalar (sig.drop 32) = some S ∧
    smul 8 (smul S B) = add (smul 8 R) (smul 8 (smul (H (sig.take 32 ++ pk ++ M)) A))

/-- Section 5.1.7 with the cofactorless group equation `[S]B = R + [k]A`. -/
def VerifiesStrict (H : List Byte → ℕ) (pk M sig : List Byte) : Prop :=
  ∃ R A S, sig.length = 64 ∧ decodePoint (sig.take 32) = some R ∧ decodePoint pk = some A ∧
    decodeScalar (sig.drop 32) = some S ∧
    smul S B = add R (smul (H (sig.take 32 ++ pk ++ M)) A)

end JwsEd25519Verify



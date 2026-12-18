-- Prove2me | Definitions.hex_a6.hex_d8.Def_JwsEddsa
-- name    : JwsEddsa
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:01:00.666967+00:00
-- url     : https://prove2.me/theorems/a6d85804-6663-5d5d-813e-02ffeeb09817
-- title:
--   Honest EdDSA signing and verification over an abstract group
-- statement:
--   **Honest EdDSA signing and verification over an abstract group (RFC 8032).** Let $G$ be an additive abelian group (the curve group), $B\in G$ the base point and $L\in\mathbb N$ with $L\cdot B=0$ (in RFC 8032, $L$ is the prime order of $B$; primality is not used here). A *codec* consists of an encoding $\mathrm{enc}:G\to \mathrm{Oct}$ into octet strings and a partial decoder $\mathrm{dec}:\mathrm{Oct}\to G\cup\{\bot\}$ with $\mathrm{dec}(\mathrm{enc}\,P)=P$ for every point $P$.
--
--   * **Signing** with secret scalar $s$ (not reduced mod $L$; $A=[s]B$) and nonce scalar $r$: $R=[r]B$, $k=H(\mathrm{enc}\,R,\mathrm{enc}\,A)$, $S=(r+k s)\bmod L$, signature $(\mathrm{enc}\,R, S)$. Here $H$ is an arbitrary function standing for the hash of $\mathrm{dom4}\Vert R\Vert A\Vert \mathrm{PH}(M)$ read as an integer, for a fixed message, flag and context.
--   * **Cofactorless verification:** decode $R$ and $A$, require $S<L$ and $[S]B=R+[k]A$ with $k=H(\text{received }R,\text{received }A)$.
--   * **Cofactored verification with cofactor $c$** (Ed448 has $c=4$): the same, with $[c][S]B=[c]R+[c][k]A$.
--
--   The octet encoding of $S$ is not modelled. Source: RFC 8032 sections 3.3, 3.4, 5.2.5, 5.2.6 and 5.2.7.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, sections 3.3 (Sign), 3.4 (Verify), 5.2.5 (Key Generation), 5.2.6 (Sign), 5.2.7 (Verify); JOSE identifier Ed448: RFC 9864 section 2.2 https://www.rfc-editor.org/rfc/rfc9864.html#section-2.2

import Mathlib

/-!
# EdDSA honest signing and verification equations over an abstract group

Source: RFC 8032 (EdDSA: Ed25519 and Ed448), sections 3.3 (Sign), 3.4 (Verify), 5.2.5 (Key
Generation), 5.2.6 (Sign) and 5.2.7 (Verify).  https://www.rfc-editor.org/rfc/rfc8032.html

Modelling choices.

* The curve group is an additive commutative group `G`; `B : G` is the base point.
  `L : ℕ` is the order of `B` (RFC 8032 Table 2: the prime group order).  The only
  property of `L` the correctness argument uses is `L • B = 0`; primality is not needed
  and is not assumed by any definition below.
* `s : ℕ` is the secret scalar (the clamped integer of RFC 8032 section 5.2.5, step 3).  It
  is NOT reduced modulo `L`.  The public point is `A = [s]B`.
* `r : ℕ` is the nonce scalar (`SHAKE256(dom4(F,C) || prefix || PH(M), 114)` read as a
  little-endian integer, RFC 8032 section 5.2.6 step 2).  It is arbitrary here.
* `Oct` is an abstract type of octet strings.  `Codec.enc` is ENC of a point and `Codec.dec`
  is the partial decoding.  The honest-signature hypothesis `dec (enc P) = some P` is part
  of the structure.
* `H R A` abstracts `k = SHAKE256(dom4(F,C) || R || A || PH(M), 114)` read as a natural
  number, for a fixed flag `F`, context `C` and message `M` (RFC 8032 section 5.2.6 step 4).
  It is an arbitrary function of the two encodings.
* `sign` returns the pair `(ENC R, S)` with `S = (r + k * s) mod L` (RFC 8032 section 3.3,
  section 5.2.6 step 5).  The octet encoding of `S` is not modelled: the pair keeps `S` as a
  natural number.
* Verification is written with the cofactor `c : ℕ` as a parameter.  The cofactored check
  is RFC 8032 section 3.4 / 5.2.7 `[c][S]B = [c]R + [c][k]A`, and the cofactorless
  check is `[S]B = R + [k]A` (section 5.2.7: "sufficient, but not required").  Both first
  decode the two encodings and require `S < L`.
-/

namespace JwsEddsa

/-- A point codec: `enc` encodes a point as an octet string and `dec` is the partial
decoder.  Every encoding of an actual point decodes back to that point. -/
structure Codec (G : Type) (Oct : Type) where
  enc : G → Oct
  dec : Oct → Option G
  dec_enc : ∀ P, dec (enc P) = some P

/-- The scalar `S = (r + k * s) mod L` of RFC 8032 section 3.3. -/
def scalarS (L r k s : ℕ) : ℕ := (r + k * s) % L

/-- Honest signing (RFC 8032 section 5.2.6): the public point is `A = [s]B`, the commitment
is `R = [r]B`, `k = H (ENC R) (ENC A)` and the signature is `(ENC R, S)`. -/
def sign {G Oct : Type} [AddCommGroup G] (cd : Codec G Oct) (B : G) (L s r : ℕ)
    (H : Oct → Oct → ℕ) : Oct × ℕ :=
  (cd.enc (r • B), scalarS L r (H (cd.enc (r • B)) (cd.enc (s • B))) s)

/-- Cofactorless verification (RFC 8032 section 5.2.7, step 3, second form): decode `R` and
the public key `A`, require `S < L`, and check `[S]B = R + [k]A` with `k = H (ENC R) (ENC A)`
computed from the received encodings. -/
def verifyCofactorless {G Oct : Type} [AddCommGroup G] (cd : Codec G Oct) (B : G) (L : ℕ)
    (H : Oct → Oct → ℕ) (Aenc : Oct) (σ : Oct × ℕ) : Prop :=
  ∃ R A : G, cd.dec σ.1 = some R ∧ cd.dec Aenc = some A ∧ σ.2 < L ∧
    σ.2 • B = R + (H σ.1 Aenc) • A

/-- Cofactored verification with cofactor `c` (RFC 8032 section 3.4 and 5.2.7, step 3, first
form; for Ed448 `c = 4`): `[c][S]B = [c]R + [c][k]A`. -/
def verifyCofactored {G Oct : Type} [AddCommGroup G] (cd : Codec G Oct) (B : G) (L c : ℕ)
    (H : Oct → Oct → ℕ) (Aenc : Oct) (σ : Oct × ℕ) : Prop :=
  ∃ R A : G, cd.dec σ.1 = some R ∧ cd.dec Aenc = some A ∧ σ.2 < L ∧
    c • (σ.2 • B) = c • R + c • ((H σ.1 Aenc) • A)

end JwsEddsa



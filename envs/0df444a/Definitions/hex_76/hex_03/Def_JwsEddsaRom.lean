-- Prove2me | Definitions.hex_76.hex_03.Def_JwsEddsaRom
-- name    : JwsEddsaRom
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T08:29:52.125352+00:00
-- url     : https://prove2.me/theorems/76032c93-f5fa-5428-97e4-f0bc580b2cc7
-- title:
--   Point-level EdDSA unforgeability game in the random-oracle model
-- statement:
--   **The point-level EdDSA unforgeability game in the random-oracle model (RFC 8032 equations, Schnorr game).** Let $A$ be an additive abelian group with a base point $B\in A$ and let $L\in\mathbb N$ be the order used for scalars. A *forger* is the one of the Schnorr signature definition `CryptologyCity_SchnorrROM`: on the public point it samples an interactive program that asks hash queries $H(R,m)$, signing queries on messages $m$, and finally outputs a forgery $(m,(R,s))$ with $R\in A$ (written multiplicatively) and $s\in\mathbb Z/L$.
--
--   * **Verifier.** $\mathrm{accepts}(B,h,R,e,s)$ holds iff the cofactorless EdDSA verification of the definition `JwsEddsa` (RFC 8032 section 5.2.7, second form) accepts the signature $(R,\,s.\mathrm{val})$ for the public point $h$, with the identity codec (a point is its own encoding and decoding never fails) and challenge $k=e.\mathrm{val}$: that is, $s.\mathrm{val}<L$ and $[s.\mathrm{val}]B=R+[e.\mathrm{val}]h$.
--   * **Game.** Sample $x\leftarrow\mathbb Z/L$ uniformly, set the public point $h=[x]B$, run the forger with a lazily sampled random oracle $H(R,m)$ (uniform on a finite nonempty challenge set $C\subseteq\mathbb Z/L$, shared by the forger and the signing oracle) and the honest signing oracle (which samples a fresh $r\leftarrow\mathbb Z/L$, sets $R=[r]B$, queries $e=H(R,m)$ and answers $(R,\,r+ex)$). On the forgery $(m,(R,s))$ query $e=H(R,m)$; the forger wins iff $\mathrm{accepts}(B,h,R,e,s)$ and $m$ was never submitted to the signing oracle. $\mathrm{eddsaEUFAdv}$ is the probability of winning.
--
--   Not modelled: octet encodings of points and scalars, the deterministic nonce derivation of RFC 8032 section 5.2.6 step 2 (the nonce is uniform here), the cofactored verification equation, the hash $\mathrm{SHAKE256}/\mathrm{SHA\text{-}512}$ and its domain separation $\mathrm{dom4}$ (the hash is a random oracle on $(R,m)$ with the public key fixed), and strong unforgeability (a forgery on an already signed message does not win). Sources: RFC 8032 sections 3.3, 3.4, 5.2.6, 5.2.7; Cryptology City, Schnorr signatures in the random-oracle model.
-- source:
--   RFC 8032 (Josefsson, Liusvaara, Jan 2017), https://www.rfc-editor.org/rfc/rfc8032.html, sections 3.3 (Sign), 3.4 (Verify), 5.2.6 (Sign) and 5.2.7 (Verify); the random-oracle Schnorr signature game: Cryptology City, https://cryptology.city/Primitives/digital-signature#schnorr-signatures and https://cryptology.city/Reductions/dlog-and-rom-to-schnorr-signatures-sch91 (published definition CryptologyCity_SchnorrROM, id 4efe456f-28d7-5667-904a-5b7c9494f104); verification equations: published definition JwsEddsa, id a6d85804-6663-5d5d-813e-02ffeeb09817

import Definitions.hex_4e.hex_fe.Def_CryptologyCity_SchnorrROM
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

/-!
# The point-level EdDSA unforgeability game in the random-oracle model

Source: RFC 8032 (EdDSA: Ed25519 and Ed448), sections 3.3 (Sign), 3.4 (Verify), 5.2.6, 5.2.7
(https://www.rfc-editor.org/rfc/rfc8032.html), together with the random-oracle Schnorr game of
`Definitions.Def_CryptologyCity_SchnorrROM` (Cryptology City, Schnorr signatures in the ROM).

Modelling choices.

* The curve group is an additive commutative group `A` with base point `B : A` of prime order
  `L`; the security theorem assumes that `B` generates all of `A` (so it models the prime-order
  subgroup, not the full Ed25519 or Ed448 curve group, whose cofactor is 8 or 4).
* The hash `H(R, A, M)` of RFC 8032 section 5.2.6 step 4 is a lazily sampled random oracle on
  the pair `(R, M)`, uniform on a finite nonempty challenge set `C ⊆ ℤ_L`; the public key `A`
  is fixed in the game, so it is not an input. The challenge is read as the integer `e.val`.
* Points are not encoded: the codec is the identity (`codec`), so there is no decoding failure
  and no encoding malleability.
* The signing oracle is the Schnorr one of `SchnorrROM`: it samples a fresh uniform nonce
  `r ← ℤ_L`, sets `R = [r]B`, queries `e = H(R, M)` and answers `(R, r + e x)`. In RFC 8032
  the nonce is derived deterministically from the key and the message; that derivation is not
  modelled.
* `accepts` is the cofactorless verification equation `[S]B = R + [k]A`, with `S < L`, of
  `JwsEddsa.verifyCofactorless`, applied to the identity codec and the challenge `k = e.val`.
* A forgery wins iff it is accepted and its message was never submitted to the signing oracle
  (existential unforgeability, not strong unforgeability).
-/

open scoped ENNReal
open CryptologyCity

namespace JwsEddsaRom

/-- The identity codec: a point is its own encoding, and decoding never fails. -/
def codec {A : Type} : JwsEddsa.Codec A A where
  enc := id
  dec := some
  dec_enc := fun _ => rfl

/-- The verifier on group elements: `accepts B h R e s` holds iff the cofactorless EdDSA
verification (`JwsEddsa.verifyCofactorless`, identity codec, base point `B`, group order `L`,
challenge `k = e.val`) accepts the signature `(R, s.val)` for the public point `h`. -/
noncomputable def accepts {A : Type} [AddCommGroup A] (B : A) {L : ℕ}
    (h R : Multiplicative A) (e s : ZMod L) : Bool :=
  haveI := Classical.propDecidable (JwsEddsa.verifyCofactorless codec B L (fun _ _ => e.val)
    (Multiplicative.toAdd h) (Multiplicative.toAdd R, s.val))
  decide (JwsEddsa.verifyCofactorless codec B L (fun _ _ => e.val)
    (Multiplicative.toAdd h) (Multiplicative.toAdd R, s.val))

/-- The EUF-CMA game for point-level EdDSA in the random-oracle model: it is the Schnorr game
of `schnorrEUFGame` (secret `x ← ℤ_L`, public point `[x]B`, lazily sampled oracle on `(R, M)`,
honest signing oracle, forger programs `SigProg`) with the verification test replaced by
`accepts`: on the forgery `(m, (R, s))` it queries `e = H(R, m)` and wins iff `accepts` holds and
`m` was never signed. -/
noncomputable def eddsaEUFGame {A : Type} [AddCommGroup A] [DecidableEq A] {M : Type*}
    [DecidableEq M] (B : A) (L : ℕ) [NeZero L] (C : Finset (ZMod L)) (hC : C.Nonempty)
    (F : SchnorrForger (Multiplicative A) M L) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod L)).bind fun x =>
    (F ((Multiplicative.ofAdd B) ^ x.val)).bind fun P =>
      (P.runReal (Multiplicative.ofAdd B) L C hC x [] []).bind fun out =>
        (roQuery C hC out.2.1 (out.1.2.1, out.1.1)).map fun eT =>
          accepts B ((Multiplicative.ofAdd B) ^ x.val) out.1.2.1 eT.1 out.1.2.2 &&
            !(out.2.2.contains out.1.1)

/-- The advantage $\Pr[\mathrm{Game}^{\mathrm{euf\text{-}cma}}_{\mathrm{EdDSA}} = 1]$. -/
noncomputable def eddsaEUFAdv {A : Type} [AddCommGroup A] [DecidableEq A] {M : Type*}
    [DecidableEq M] (B : A) (L : ℕ) [NeZero L] (C : Finset (ZMod L)) (hC : C.Nonempty)
    (F : SchnorrForger (Multiplicative A) M L) : ℝ≥0∞ :=
  eddsaEUFGame B L C hC F true

end JwsEddsaRom



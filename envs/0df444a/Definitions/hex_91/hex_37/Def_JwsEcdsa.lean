-- Prove2me | Definitions.hex_91.hex_37.Def_JwsEcdsa
-- name    : JwsEcdsa
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T19:59:17.362214+00:00
-- url     : https://prove2.me/theorems/91372b35-124c-5edd-aee1-69c45923fac5
-- title:
--   ECDSA signing and verification over an abstract group
-- statement:
--   **ECDSA over an abstract group.** Let $G$ be an additive abelian group (the point group of an elliptic curve, with identity $0$ standing for the point at infinity) and $P\in G$ the base point. Scalars are natural numbers acting by repeated addition. Let $x_r : G\to\mathbb Z/n$ be a function standing for "affine $x$-coordinate, converted to an integer, reduced modulo $n$", and let $e\in\mathbb Z/n$ be the hash-derived integer.
--
--   * **Public key.** $Q = d\cdot P$.
--   * **Signing** with private key $d$ and per-message secret $k$: $R=k\cdot P$, $r = x_r(R)$, $s = k^{-1}(e + r d)\bmod n$. If $r=0$ or $s=0$ the standard retries with a new $k$; here signing returns no value in that case, and otherwise returns $(r,s)$.
--   * **Verification** of $(r,s)$ against $Q$: reject unless $r\ne0$ and $s\ne 0$; put $w=s^{-1}$, $u = e w$, $v = r w$ (modulo $n$), $X = u\cdot P + v\cdot Q$; reject if $X=0$; accept exactly when $x_r(X)=r$.
--
--   Inverses are those of $\mathbb Z/n$ (Lean's total inverse, which is $0$ at $0$); the theorems only use them at nonzero elements of a field. Nothing here fixes a curve, a hash function, a nonce generator or an encoding of $(r,s)$.
--
--   Source: FIPS 186-5 sections 6.4.1 and 6.4.2; RFC 6979 section 2.4 steps 1 to 4 (formula for $s$).
-- source:
--   FIPS 186-5 (NIST, Feb 2023), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf, section 6.4.1 (signature generation, printed p. 24) and section 6.4.2 (verification, printed p. 25); RFC 6979 section 2.4 steps 1-4, https://www.rfc-editor.org/rfc/rfc6979.html#section-2.4

import Mathlib

/-!
# ECDSA over an abstract group (signing and verification)

Source: FIPS 186-5, Sections 6.4.1 (signature generation, steps 3-9, 11-12) and 6.4.2
(signature verification, steps 1 and 4-9); RFC 6979, Section 2.4 (steps 1-4).
https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf
https://www.rfc-editor.org/rfc/rfc6979.html#section-2.4

Model.
* `G` is an additive abelian group (the curve's point group), `0 : G` is the identity
  element (the point at infinity), and `P : G` is the fixed generator (base point).
* `n` is the (prime) order of `G`. Scalars `d`, `k` are natural numbers, acting by `•`
  (repeated addition); the scalars `u`, `v` of verification are the canonical
  representatives `ZMod.val` of residues modulo `n`. No assumption on `G` beyond the group
  axioms is made in the definitions; primality and the order are hypotheses of the theorems.
* `xr : G → ZMod n` is the conversion "x-coordinate of the affine point, converted to an
  integer, reduced modulo `n`" (FIPS 186-5, 6.4.1 steps 6-8). It is an arbitrary function;
  its value on the identity is never used by an accepting verification.
* `e : ZMod n` is the hash-derived integer `e` (FIPS 186-5, 6.4.1 step 2) reduced modulo
  `n`; all later arithmetic is modulo `n`, so reduction is harmless. It is arbitrary.
* Integers `r`, `s` in the interval `[1, n-1]` correspond to nonzero elements of `ZMod n`.
-/

namespace JwsEcdsa

variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- Public key `Q = d * P` (FIPS 186-5, key pair relation). -/
def publicKey (P : G) (d : ℕ) : G := d • P

/-- First signature component `r = xr(k * P) mod n` (6.4.1, steps 5-8). -/
def sigR (xr : G → ZMod n) (P : G) (k : ℕ) : ZMod n := xr (k • P)

/-- Second signature component `s = k^{-1} * (e + r * d) mod n` (6.4.1, steps 4 and 9;
RFC 6979 2.4 step 4). The inverse is the inverse in `ZMod n`. -/
def sigS (xr : G → ZMod n) (P : G) (e : ZMod n) (d k : ℕ) : ZMod n :=
  (k : ZMod n)⁻¹ * (e + sigR xr P k * (d : ZMod n))

/-- ECDSA signing for fixed private key `d`, per-message secret `k` and hash value `e`.
Returns `none` when `r = 0` or `s = 0` (the source then retries with a new `k` or reports
failure, 6.4.1 step 11), and `some (r, s)` otherwise. -/
def sign (xr : G → ZMod n) (P : G) (e : ZMod n) (d k : ℕ) : Option (ZMod n × ZMod n) :=
  if sigR xr P k = 0 ∨ sigS xr P e d k = 0 then none
  else some (sigR xr P k, sigS xr P e d k)

/-- The point `R1 = [u] P + [v] Q` of verification, with `w = s^{-1}`, `u = e * w` and
`v = r * w` modulo `n` (6.4.2, steps 4-6). -/
def verifyPoint (P Q : G) (e r s : ZMod n) : G :=
  (e * s⁻¹).val • P + (r * s⁻¹).val • Q

/-- ECDSA verification of `(r, s)` for hash value `e` and public key `Q` (6.4.2):
`r, s` in `[1, n-1]` (nonzero in `ZMod n`), `R1` not the identity, and `xr R1 = r`. -/
def verify (xr : G → ZMod n) (P Q : G) (e : ZMod n) (sig : ZMod n × ZMod n) : Prop :=
  sig.1 ≠ 0 ∧ sig.2 ≠ 0 ∧ verifyPoint P Q e sig.1 sig.2 ≠ 0 ∧
    xr (verifyPoint P Q e sig.1 sig.2) = sig.1

end JwsEcdsa



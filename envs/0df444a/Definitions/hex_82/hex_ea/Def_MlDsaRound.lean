-- Prove2me | Definitions.hex_82.hex_ea.Def_MlDsaRound
-- name    : MlDsaRound
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:53:38.589163+00:00
-- url     : https://prove2.me/theorems/82ea0b7d-373f-557a-9c73-32dcbe072a03
-- title:
--   ML-DSA Power2Round, Decompose, HighBits, LowBits, MakeHint, UseHint (FIPS 204 Section 7.4)
-- statement:
--   **ML-DSA rounding and hint functions.** FIPS 204 works in $\mathbb Z_q$ with $q=8380417$, and splits each coefficient into high and low parts. For a positive integer $a$, $m\bmod^{\pm}a$ is the unique $m'\equiv m\pmod a$ with $-\lceil a/2\rceil<m'\le\lfloor a/2\rfloor$. For $r\in\mathbb Z_q$ write $r^+=r\bmod q\in[0,q)$.
--
--   * **Power2Round** (Algorithm 35): $r_0=r^+\bmod^{\pm}2^d$, result $\big((r^+-r_0)/2^d,\;r_0\big)$.
--   * **Decompose** (Algorithm 36): $r_0=r^+\bmod^{\pm}2\gamma_2$. If $r^+-r_0=q-1$ the result is $(0,\,r_0-1)$. Otherwise it is $\big((r^+-r_0)/(2\gamma_2),\;r_0\big)$. HighBits and LowBits (Algorithms 37, 38) are its first and second components.
--   * **MakeHint$(z,r)$** (Algorithm 39): the bit $[\![\,\mathrm{HighBits}(r)\ne\mathrm{HighBits}(r+z)\,]\!]$.
--   * **UseHint$(h,r)$** (Algorithm 40): with $m=(q-1)/(2\gamma_2)$ and $(r_1,r_0)=\mathrm{Decompose}(r)$, return $r_1$ if $h=0$, $(r_1+1)\bmod m$ if $h=1$ and $r_0>0$, and $(r_1-1)\bmod m$ if $h=1$ and $r_0\le0$.
--
--   The parameters $q$, $d$ and $\gamma_2$ are arguments ($d=13$ and $\gamma_2\in\{(q-1)/88,(q-1)/32\}$ in FIPS 204 Table 1). The functions act on one coefficient. FIPS 204 applies them coefficientwise to vectors of polynomials (Section 7.4). Not modeled: polynomials, the NTT, and any signing or verification algorithm.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 2.3 (mod, mod±), Section 7.4 and Algorithms 35 to 40; the mathematical properties are discussed in Section 2.4 of the CRYSTALS-Dilithium specification that FIPS 204 cites

import Mathlib

/-!
# ML-DSA rounding and hint functions (NIST FIPS 204, Sections 2.3 and 7.4)

Integers stand for elements of `Z_q`; every function first reduces its argument modulo `q`
with `r % q` (Euclidean remainder, in `[0, q)`).  The parameters `q`, `d` and `gamma2` are
explicit arguments, as in FIPS 204 Table 1 (`q = 8380417`, `d = 13`, `gamma2 = (q - 1) / 88` or
`(q - 1) / 32`).

* `modPM m a` is `m mod± a` of Section 2.3: the unique `m'` congruent to `m` modulo `a` with
  `-⌈a/2⌉ < m' ≤ ⌊a/2⌋`.
* `power2Round` is Algorithm 35, `decompose` is Algorithm 36 (including the special case
  `r⁺ - r0 = q - 1`), `highBits` and `lowBits` are Algorithms 37 and 38, `makeHint` is
  Algorithm 39 and `useHint` is Algorithm 40.  The division in Algorithms 35 and 36 is exact.

The functions act on single coefficients.  FIPS 204 applies them coefficientwise to polynomial
vectors (Section 7.4).  Not modeled: polynomials, vectors, the NTT and any signing or
verification algorithm.
-/

namespace MlDsaRound

/-- `m mod± a` (Section 2.3): the representative of `m` modulo `a` in `(-⌈a/2⌉, ⌊a/2⌋]`. -/
def modPM (m : ℤ) (a : ℕ) : ℤ :=
  if m % (a : ℤ) ≤ ((a / 2 : ℕ) : ℤ) then m % (a : ℤ) else m % (a : ℤ) - (a : ℤ)

/-- Algorithm 35 `Power2Round`: `r⁺ = r mod q`, `r0 = r⁺ mod± 2^d`, result `((r⁺ - r0) / 2^d, r0)`. -/
def power2Round (q d : ℕ) (r : ℤ) : ℤ × ℤ :=
  let rp := r % (q : ℤ)
  let r0 := modPM rp (2 ^ d)
  ((rp - r0) / (2 ^ d : ℤ), r0)

/-- Algorithm 36 `Decompose`: `r⁺ = r mod q`, `r0 = r⁺ mod± 2*gamma2`; if `r⁺ - r0 = q - 1` the
result is `(0, r0 - 1)`, otherwise `((r⁺ - r0) / (2*gamma2), r0)`. -/
def decompose (q gamma2 : ℕ) (r : ℤ) : ℤ × ℤ :=
  let rp := r % (q : ℤ)
  let r0 := modPM rp (2 * gamma2)
  if rp - r0 = (q : ℤ) - 1 then (0, r0 - 1) else ((rp - r0) / (2 * (gamma2 : ℤ)), r0)

/-- Algorithm 37 `HighBits`. -/
def highBits (q gamma2 : ℕ) (r : ℤ) : ℤ := (decompose q gamma2 r).1

/-- Algorithm 38 `LowBits`. -/
def lowBits (q gamma2 : ℕ) (r : ℤ) : ℤ := (decompose q gamma2 r).2

/-- Algorithm 39 `MakeHint`: the hint bit says whether adding `z` to `r` changes the high bits. -/
def makeHint (q gamma2 : ℕ) (z r : ℤ) : Bool :=
  decide (highBits q gamma2 r ≠ highBits q gamma2 (r + z))

/-- Algorithm 40 `UseHint`, with `m = (q - 1) / (2*gamma2)`: with hint `0` return the high bits
`r1`; with hint `1` return `(r1 + 1) mod m` if `r0 > 0` and `(r1 - 1) mod m` otherwise. -/
def useHint (q gamma2 : ℕ) (h : Bool) (r : ℤ) : ℤ :=
  let m : ℤ := (((q - 1) / (2 * gamma2) : ℕ) : ℤ)
  let p := decompose q gamma2 r
  if h = true ∧ 0 < p.2 then (p.1 + 1) % m
  else if h = true then (p.1 - 1) % m
  else p.1

end MlDsaRound



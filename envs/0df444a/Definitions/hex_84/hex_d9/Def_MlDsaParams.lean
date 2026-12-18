-- Prove2me | Definitions.hex_84.hex_d9.Def_MlDsaParams
-- name    : MlDsaParams
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T23:35:00.582798+00:00
-- url     : https://prove2.me/theorems/84d9f6e0-cfec-5b3d-8f60-8dbc2da9dca7
-- title:
--   ML-DSA parameter sets and encoded sizes (FIPS 204 Table 1)
-- statement:
--   **ML-DSA parameter sets and encoded sizes.** FIPS 204 Table 1 fixes, for each of ML-DSA-44, ML-DSA-65 and ML-DSA-87, the modulus $q=8380417$, the root of unity $\zeta=1753$, the number $d=13$ of dropped bits, the challenge weight $\tau$, the collision strength $\lambda$, the ranges $\gamma_1$ and $\gamma_2$, the matrix dimensions $(k,\ell)$, the private key range $\eta$ and the hint bound $\omega$:
--
--   | | $\tau$ | $\lambda$ | $\gamma_1$ | $\gamma_2$ | $(k,\ell)$ | $\eta$ | $\omega$ |
--   | --- | ---: | ---: | ---: | --- | --- | ---: | ---: |
--   | ML-DSA-44 | 39 | 128 | $2^{17}$ | $(q-1)/88$ | $(4,4)$ | 2 | 80 |
--   | ML-DSA-65 | 49 | 192 | $2^{19}$ | $(q-1)/32$ | $(6,5)$ | 4 | 55 |
--   | ML-DSA-87 | 60 | 256 | $2^{19}$ | $(q-1)/32$ | $(8,7)$ | 2 | 75 |
--
--   The derived value is $\beta=\tau\eta$. The byte lengths that appear in the types of the key generation, signing and verification algorithms are
--   $$|pk| = 32+32k(\mathrm{bitlen}(q-1)-d),\quad |sk| = 32+32+64+32\big((\ell+k)\,\mathrm{bitlen}(2\eta)+dk\big),\quad |\sigma| = \lambda/4+32\ell\,(1+\mathrm{bitlen}(\gamma_1-1))+\omega+k,$$
--   where $\mathrm{bitlen}(a)$ is the number of binary digits of $a$ ($\mathrm{bitlen}\,32=6$). The definition records only these parameters and formulas. It does not model the security-strength column, the challenge entropy or repetition columns of Table 1, any algorithm of FIPS 204, or the seed form of the private key used in JOSE.
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 2.3 (bitlen), Section 4 Tables 1 and 2, Algorithms 1 to 3 and 6 to 8 (length formulas); RFC 9964 (May 2026) https://www.rfc-editor.org/rfc/rfc9964.html Table 1 and Section 5 for the JOSE use

import Mathlib

/-!
# ML-DSA parameter sets and encoded sizes (NIST FIPS 204, Sections 2.3, 4 and 5)

`ParamSet` records the parameters of FIPS 204 Table 1 that the algorithms use:
the modulus `q`, a root of unity `zeta`, the dropped bit count `d`, the challenge weight `tau`,
the collision strength `lam`, the ranges `gamma1` and `gamma2`, the matrix dimensions `(k, l)`,
the private key range `eta` and the hint bound `omega`.
`beta` is derived as `tau * eta`, as in the table.
The three sets are ML-DSA-44, ML-DSA-65 and ML-DSA-87.

`pkBytes`, `skBytes` and `sigBytes` are the byte-length formulas that appear in the input and
output types of FIPS 204 Algorithms 1 to 3 and 6 to 8 (Section 5 and 6):
public key `32 + 32 * k * (bitlen (q - 1) - d)`, private key
`32 + 32 + 64 + 32 * ((l + k) * bitlen (2 * eta) + d * k)`, signature
`lam / 4 + l * 32 * (1 + bitlen (gamma1 - 1)) + omega + k`.

Not modeled: the security-strength column, the challenge entropy and repetition columns of
Table 1, any algorithm of FIPS 204, and the seed form of the private key used by JOSE.
-/

namespace MlDsaParams

/-- Bit length of a positive integer, as in FIPS 204 Section 2.3 (`bitlen 32 = 6`,
`bitlen 31 = 5`): the number of binary digits. -/
def bitlen (a : ℕ) : ℕ := Nat.size a

/-- The parameters of FIPS 204 Table 1 that the algorithms use. -/
structure ParamSet where
  q : ℕ
  zeta : ℕ
  d : ℕ
  tau : ℕ
  lam : ℕ
  gamma1 : ℕ
  gamma2 : ℕ
  k : ℕ
  l : ℕ
  eta : ℕ
  omega : ℕ

/-- `beta = tau * eta` (Table 1). -/
def ParamSet.beta (P : ParamSet) : ℕ := P.tau * P.eta

/-- Public key length in bytes (Algorithms 1 and 6). -/
def ParamSet.pkBytes (P : ParamSet) : ℕ := 32 + 32 * P.k * (bitlen (P.q - 1) - P.d)

/-- Private key length in bytes (Algorithms 1 and 6). -/
def ParamSet.skBytes (P : ParamSet) : ℕ :=
  32 + 32 + 64 + 32 * ((P.l + P.k) * bitlen (2 * P.eta) + P.d * P.k)

/-- Signature length in bytes (Algorithms 2, 3, 7 and 8). -/
def ParamSet.sigBytes (P : ParamSet) : ℕ :=
  P.lam / 4 + P.l * 32 * (1 + bitlen (P.gamma1 - 1)) + P.omega + P.k

/-- ML-DSA-44 (Table 1). `gamma2 = (q - 1) / 88`. -/
def mlDsa44 : ParamSet :=
  { q := 8380417, zeta := 1753, d := 13, tau := 39, lam := 128, gamma1 := 2 ^ 17,
    gamma2 := (8380417 - 1) / 88, k := 4, l := 4, eta := 2, omega := 80 }

/-- ML-DSA-65 (Table 1). `gamma2 = (q - 1) / 32`. -/
def mlDsa65 : ParamSet :=
  { q := 8380417, zeta := 1753, d := 13, tau := 49, lam := 192, gamma1 := 2 ^ 19,
    gamma2 := (8380417 - 1) / 32, k := 6, l := 5, eta := 4, omega := 55 }

/-- ML-DSA-87 (Table 1). `gamma2 = (q - 1) / 32`. -/
def mlDsa87 : ParamSet :=
  { q := 8380417, zeta := 1753, d := 13, tau := 60, lam := 256, gamma1 := 2 ^ 19,
    gamma2 := (8380417 - 1) / 32, k := 8, l := 7, eta := 2, omega := 75 }

end MlDsaParams



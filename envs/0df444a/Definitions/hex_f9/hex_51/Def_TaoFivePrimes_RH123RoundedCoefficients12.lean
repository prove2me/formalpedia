-- Prove2me | Definitions.hex_f9.hex_51.Def_TaoFivePrimes_RH123RoundedCoefficients12
-- name    : TaoFivePrimes_RH123RoundedCoefficients12
-- status  : Definition
-- author  : @Johan Mercedes
-- created : 2026-10-27T22:34:49.117874+00:00
-- url     : https://prove2.me/theorems/f951d60d-5f3a-4e7a-bfbd-265f9ba2abcd
-- title:
--   Candidate local xi coefficients at height 123
-- statement:
--   This list records forty candidate integer numerators with denominator $10^{12}$ for a local polynomial centered at $1/2+123i$, after scaling xi by $10^{40}$. Agreement with the translated moment polynomial and the analytic approximation is proved separately.
-- source:
--   Exact translation of candidate Mellin moment data for the height-123 xi polynomial. The earlier theta-jet and Mellin framework is due to sometik179 and Gabewhigham; the additional rounded data and translation certificates are new.

/- Candidate 40-term height-123 local xi coefficients, denominator 10^12.
The Mellin-moment framework is due to sometik179 and Gabewhigham. This list
alone asserts no analytic approximation or zeta-zero statement. -/
import Mathlib.Data.Int.Basic
set_option autoImplicit false
@[noinline] def TaoFivePrimes_RH123RoundedCoefficients12 : List ℤ := [4647178851024, 83021578150682, -83296984660231, -15730503655069, 32500612350814, -8610807098957, -878679596839, 792485194221, -111404126673, -11443038148, 5153181728, -422412006, -53890668, 13568607, -633687, -113028, 17575, -394, -123, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]



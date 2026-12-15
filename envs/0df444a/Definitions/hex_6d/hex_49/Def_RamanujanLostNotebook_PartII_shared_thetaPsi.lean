-- Prove2me | Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi
-- name    : RamanujanLostNotebook_PartII_shared_thetaPsi
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:17:19.607982+00:00
-- url     : https://prove2.me/theorems/6d4987a4-75c9-4290-8a05-fa18a6ef3f05
-- title:
--   Ramanujan's Lost Notebook Part II, shared: thetaPsi
-- statement:
--   Ramanujan's `ψ(q) = f(q, q^3) = ∑_{n ≥ 0} q^{n(n+1)/2}` ((1.4.10), p. 17; (8.1.3), p. 174).
--   The exponent `n * (n + 1) / 2` is exact natural-number division, since `n(n+1)` is even.
--
--   Domain: `‖q‖ < 1`, where the series converges absolutely.  The product form
--   `ψ(q) = (q^2; q^2)_∞ / (q; q^2)_∞` printed in (1.4.10) and the equality
--   `thetaPsi q = ramanujanTheta q (q ^ 3)` are theorems.
--   Totalization: for `‖q‖ ≥ 1` the terms do not tend to `0` and the value is `0`;
--   `thetaPsi 0 = 1`.
--   Reference: Taylor expansion `1 + q + q^3 + q^6 + q^10 + q^15 + …`;
--   `thetaPsi (1/5) = 1.2080641024327700971…`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartII

/-- Ramanujan's `ψ(q) = f(q, q^3) = ∑_{n ≥ 0} q^{n(n+1)/2}` ((1.4.10), p. 17; (8.1.3), p. 174).
The exponent `n * (n + 1) / 2` is exact natural-number division, since `n(n+1)` is even.

Domain: `‖q‖ < 1`, where the series converges absolutely.  The product form
`ψ(q) = (q^2; q^2)_∞ / (q; q^2)_∞` printed in (1.4.10) and the equality
`thetaPsi q = ramanujanTheta q (q ^ 3)` are theorems.
Totalization: for `‖q‖ ≥ 1` the terms do not tend to `0` and the value is `0`;
`thetaPsi 0 = 1`.
Reference: Taylor expansion `1 + q + q^3 + q^6 + q^10 + q^15 + …`;
`thetaPsi (1/5) = 1.2080641024327700971…`. -/
def thetaPsi (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2)

end RamanujanLostNotebook.PartII

end



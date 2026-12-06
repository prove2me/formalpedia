-- Prove2me | Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
-- name    : RamanujanLostNotebook_PartI_shared_thetaPhi
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:12:05.605492+00:00
-- url     : https://prove2.me/theorems/cbeeb52f-3a9e-4dfe-bc14-66694b63b65e
-- title:
--   Ramanujan's Lost Notebook Part I, shared: thetaPhi
-- statement:
--   Ramanujan's `φ(q) = f(q, q) = ∑_{n ∈ ℤ} q^{n^2}` ((1.1.6), p. 11), with the natural
--   exponent `n.natAbs ^ 2`.  The book's `φ(-q)` is `thetaPhi (-q)`.
--
--   Domain: `‖q‖ < 1`, where the series converges absolutely.  The product forms printed in
--   (1.1.6), `φ(q) = (-q; q^2)_∞^2 (q^2; q^2)_∞ = (-q; -q)_∞ / (q; -q)_∞`, and the equality
--   `thetaPhi q = ramanujanTheta q q` are theorems, not part of the definition.
--   Totalization: for `‖q‖ ≥ 1` the terms do not tend to `0` and the value is `0`.  At `q = 0`
--   only the term `n = 0` survives (`0 ^ 0 = 1`) and the value is `1`.
--   Reference: Taylor expansion `1 + 2q + 2q^4 + 2q^9 + 2q^16 + …`;
--   `thetaPhi (1/5) = 1.4032010240131072067…`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Ramanujan's `φ(q) = f(q, q) = ∑_{n ∈ ℤ} q^{n^2}` ((1.1.6), p. 11), with the natural
exponent `n.natAbs ^ 2`.  The book's `φ(-q)` is `thetaPhi (-q)`.

Domain: `‖q‖ < 1`, where the series converges absolutely.  The product forms printed in
(1.1.6), `φ(q) = (-q; q^2)_∞^2 (q^2; q^2)_∞ = (-q; -q)_∞ / (q; -q)_∞`, and the equality
`thetaPhi q = ramanujanTheta q q` are theorems, not part of the definition.
Totalization: for `‖q‖ ≥ 1` the terms do not tend to `0` and the value is `0`.  At `q = 0`
only the term `n = 0` survives (`0 ^ 0 = 1`) and the value is `1`.
Reference: Taylor expansion `1 + 2q + 2q^4 + 2q^9 + 2q^16 + …`;
`thetaPhi (1/5) = 1.4032010240131072067…`. -/
def thetaPhi (q : ℂ) : ℂ :=
  ∑' n : ℤ, q ^ (n.natAbs ^ 2)

end RamanujanLostNotebook.PartI

end



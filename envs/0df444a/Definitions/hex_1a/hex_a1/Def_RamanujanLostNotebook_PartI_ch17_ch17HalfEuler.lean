-- Prove2me | Definitions.hex_1a.hex_a1.Def_RamanujanLostNotebook_PartI_ch17_ch17HalfEuler
-- name    : RamanujanLostNotebook_PartI_ch17_ch17HalfEuler
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:05:40.091961+00:00
-- url     : https://prove2.me/theorems/1aa14bc8-2b0d-4ea4-b93b-08e737f19554
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 17: ch17HalfEuler
-- statement:
--   The analytic square root of f(-exp(w)) on Re(w)<0, positive for negative
--   real w. Each factor 1-exp((k+1)*w) lies in the open right half-plane, so
--   its principal logarithm is unambiguous. The factors below are its analytic
--   square roots, approach 1 geometrically, and their product converges to a
--   nonzero value. Its square is the Euler product; that fact needs a proof.
--   Used to specify the sign left implicit in (17.2.19), p.379.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The analytic square root of f(-exp(w)) on Re(w)<0, positive for negative
real w. Each factor 1-exp((k+1)*w) lies in the open right half-plane, so
its principal logarithm is unambiguous. The factors below are its analytic
square roots, approach 1 geometrically, and their product converges to a
nonzero value. Its square is the Euler product; that fact needs a proof.
Used to specify the sign left implicit in (17.2.19), p.379. -/
noncomputable def ch17HalfEuler (w : ℂ) : ℂ :=
  ∏' k : ℕ, Complex.exp
    (Complex.log (1 - Complex.exp (((k + 1 : ℕ) : ℂ) * w)) / 2)

end RamanujanLostNotebook.PartI

end



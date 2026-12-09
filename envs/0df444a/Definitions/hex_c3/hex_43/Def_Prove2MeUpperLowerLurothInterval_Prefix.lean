-- Prove2me | Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
-- name    : Prove2MeUpperLowerLurothInterval_Prefix
-- status  : Definition
-- author  : @もち
-- created : 2026-12-09T10:54:57.848963+00:00
-- url     : https://prove2.me/theorems/c343254d-276e-55e0-b25c-ea4c22c7dd69
-- title:
--   Inverse Lüroth branch maps and finite-word compositions
-- statement:
--   The inverse Lüroth branch maps $f_d(t) = 1/d + (d(d-1))^{-1} t$ and their composition $f_w$ along a finite word $w$ of digits.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 2)

import Mathlib

namespace Prove2MeUpperLowerLurothInterval

noncomputable def lurothBranch (d : ℕ) (t : ℝ) : ℝ :=
  1 / (d : ℝ) + ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * t

noncomputable def lurothWord (w : List ℕ) (t : ℝ) : ℝ :=
  w.foldr lurothBranch t

end Prove2MeUpperLowerLurothInterval



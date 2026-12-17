-- Prove2me | Definitions.hex_e6.hex_40.Def_FbddLow_BinaryInputBound
-- name    : FbddLow_BinaryInputBound
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T05:30:12.059015+00:00
-- url     : https://prove2.me/theorems/e6400688-6011-5c8c-bbc1-f0ec9e1aa6a0
-- title:
--   Univariate cap-aware cost polynomial
-- statement:
--   `capAwareUnivariateCost` evaluates the multivariate `capAwareCostPoly` after substituting the same polynomial variable X for each of its five size variables. It is a polynomial encoding the specified cost expression, not by itself a runtime theorem or a bit-machine complexity claim.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_1a.hex_88.Def_FbddLow_BitEncoding
import Definitions.hex_e6.hex_22.Def_FbddLow_BinaryCap
import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace FbddLow.BinaryStorage







/-- Substitute one ordinary variable for every size parameter. -/
noncomputable def capAwareUnivariateCost : Polynomial ℕ :=
  MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) capAwareCostPoly











end FbddLow.BinaryStorage



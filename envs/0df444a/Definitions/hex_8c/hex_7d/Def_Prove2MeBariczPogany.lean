-- Prove2me | Definitions.hex_8c.hex_7d.Def_Prove2MeBariczPogany
-- name    : Prove2MeBariczPogany
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:00:22.25831+00:00
-- url     : https://prove2.me/theorems/8c7d91b0-0282-536f-a2b8-74749d813a35
-- title:
--   Strict positivity of the Baricz–Pogány asymptotic coefficient differences — definitions
-- statement:
--   The signed raw coefficient is the product over the first n positive odd integers divided by the displayed normalization. The formal quotient divides the order-ν series by the order-(ν+1) series. Each series has constant term one.
-- source:
--   Baricz and Pogány, Probabilistic and Analytical Aspects of the Symmetric and Generalized Kaiser–Bessel Window Function, §4.4, https://link.springer.com/article/10.1007/s00365-023-09627-3

import Mathlib

namespace Prove2MeBariczPogany

open scoped BigOperators

noncomputable def raw (ν : ℝ) (n : ℕ) : ℝ :=
  (-1:ℝ)^n * (∏ k ∈ Finset.range n, (4*ν^2-(2*(k:ℝ)+1)^2)) /
    (8^n*(Nat.factorial n:ℝ))

noncomputable def quotient (ν : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (raw ν) * (PowerSeries.mk (raw (ν+1)))⁻¹

end Prove2MeBariczPogany



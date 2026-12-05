-- Prove2me | Definitions.hex_3a.hex_b6.Def_CamposSpherePacking_discretizationDegreeScale
-- name    : CamposSpherePacking_discretizationDegreeScale
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T11:56:34.126978+00:00
-- url     : https://prove2.me/theorems/3ab6f07c-47ef-529c-9070-314e6dca8550
-- title:
--   Discretization degree scale
-- statement:
--   For each natural number $d$, this function returns $\left(d/(4\log d)\right)^{d/2}$, with the base and exponent interpreted in the real numbers using Lean’s real-power operation.
-- source:
--   Campos, Jenssen, Michelen, and Sahasrabudhe, “A new lower bound for sphere packing,” arXiv:2312.10026, Lemma 2.1, https://arxiv.org/abs/2312.10026

import Mathlib
noncomputable section
namespace CamposSpherePacking
/-- The degree scale used in the finite discretization. -/
def discretizationDegreeScale (d : ℕ) : ℝ :=
  Real.rpow ((d : ℝ) / (4 * Real.log (d : ℝ))) ((d : ℝ) / 2)
end CamposSpherePacking



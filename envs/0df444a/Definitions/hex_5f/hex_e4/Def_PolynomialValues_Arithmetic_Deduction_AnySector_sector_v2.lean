-- Prove2me | Definitions.hex_5f.hex_e4.Def_PolynomialValues_Arithmetic_Deduction_AnySector_sector_v2
-- name    : PolynomialValues_Arithmetic_Deduction_AnySector_sector_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:48.0225+00:00
-- url     : https://prove2.me/theorems/5fe4f227-4bf8-584f-b02b-1093249f745b
-- title:
--   Sector in the plane
-- statement:
--   The set of points in polar form with nonnegative radius and angle between $s$ and $t$.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:38

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues
namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction

def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}



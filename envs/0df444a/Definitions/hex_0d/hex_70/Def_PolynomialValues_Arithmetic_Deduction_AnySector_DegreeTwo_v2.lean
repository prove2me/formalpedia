-- Prove2me | Definitions.hex_0d.hex_70.Def_PolynomialValues_Arithmetic_Deduction_AnySector_DegreeTwo_v2
-- name    : PolynomialValues_Arithmetic_Deduction_AnySector_DegreeTwo_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:02.606492+00:00
-- url     : https://prove2.me/theorems/0d708319-8a5a-568d-85a1-1a5c07ec0a42
-- title:
--   Degree two for any sector
-- statement:
--   The statement that if a real polynomial in two variables bijects the integer points of a sector with positive angle width onto the natural numbers, then it has degree 2.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:41

import Mathlib
import Definitions.hex_5f.hex_e4.Def_PolynomialValues_Arithmetic_Deduction_AnySector_sector_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues
namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction

def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2



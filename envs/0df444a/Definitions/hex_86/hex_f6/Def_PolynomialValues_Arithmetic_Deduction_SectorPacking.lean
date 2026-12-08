-- Prove2me | Definitions.hex_86.hex_f6.Def_PolynomialValues_Arithmetic_Deduction_SectorPacking
-- name    : PolynomialValues_Arithmetic_Deduction_SectorPacking
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:49.080148+00:00
-- url     : https://prove2.me/theorems/86f67773-109a-51ef-a7d0-2877a60ae0a5
-- title:
--   Polynomials bijecting a sector with the naturals
-- statement:
--   The statement that a real polynomial in two variables that bijects the lattice points under a line of slope $\alpha > 0$ onto the natural numbers has degree 2 and rational $\alpha$.
-- source:
--   alpo.ge/statements_only, PolynomialValues.lean:29

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PolynomialValues
namespace Arithmetic.Deduction
open MvPolynomial

def SectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2 ∧ ¬ Irrational α



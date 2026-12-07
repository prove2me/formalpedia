-- Prove2me | solution 2 for PI.OpWords.Ed_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:21.17382+00:00
-- url     : https://prove2.me/submissions/fc447fa4-4f19-4ada-a690-67f855c24930

import Mathlib
import Definitions.hex_a5.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_KappaRight
import Definitions.hex_c9.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_KappaCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finsupp
noncomputable section
open PI PI.OpWords
variable {K : Type} [Field K] {k d : ℕ}
theorem solution (a b : Fin k) (F : ↥(homogeneousSubmodule (Fin k) K d)) :
    (Formalism.MainNotions.TestSideCounting.Ed K k d a b F : MvPolynomial (Fin k) K) = X a * pderiv b (F : MvPolynomial (Fin k) K) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)

-- Prove2me | solution 2 for ReciprocityTheory.AnForm.R.JacobianCriterionAlt.algebraMap_eq_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:28:53.290769+00:00
-- url     : https://prove2.me/submissions/ac819cac-6a89-4778-9eaf-75026edee8a5

import Definitions.hex_cf.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChartA
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_27.hex_95.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.JacobianCriterionAlt
open MvPolynomial IsLocalRing
noncomputable section
variable {n : ℕ} (p : Fin n → ℂ) (K : Ideal (MvPolynomial (Fin n) ℂ)) [IsLocalRing (locR K p)]
theorem solution (c : ℂ) : algebraMap ℂ (locR K p) c = psi p K (C c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

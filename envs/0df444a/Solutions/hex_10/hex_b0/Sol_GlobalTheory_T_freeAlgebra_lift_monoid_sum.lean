-- Prove2me | solution 1 for GlobalTheory.T.freeAlgebra_lift_monoid_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:17.436484+00:00
-- url     : https://prove2.me/submissions/2bfbebaf-307e-4bb9-85d0-8886ba447ee0

import Mathlib
import Definitions.hex_70.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeAlgebraLiftMonoidSum
import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeAlgebraLiftMonoidSumStatement
import Theorems.hex_dc.hex_bb.Thm_GlobalTheory_freeAlgebra_lift_eq_sum_monomials

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
theorem solution : ∀ {B : Type} [Ring B] [Algebra ℂ B] {X : Type} (f : X → B) (p : FreeAlgebra ℂ X), FreeAlgebra.lift ℂ f p = Finsupp.sum (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff fun (w : FreeMonoid X) (c : ℂ) => c • (w.toList.map f).prod := by
  first | exact @GlobalTheory.freeAlgebra_lift_eq_sum_monomials | exact GlobalTheory.freeAlgebra_lift_eq_sum_monomials | (intros; apply GlobalTheory.freeAlgebra_lift_eq_sum_monomials <;> assumption)

-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.taylor_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:29:38.211054+00:00
-- url     : https://prove2.me/submissions/7f56cf6c-1ab5-451f-9258-08a435f05581

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_ConjSeries_taylor_eq_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ProdThetaConj
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped BigOperators
variable {D : D7} {N N' : ℕ} {s : ℂ →+* ℂ}
namespace GlobalTheory.ProdThetaConj
theorem _root_.solution {F : VC D N N' → ℂ} (h : Differentiable ℂ F) (a : ℂ) (α : Mono D N N') :
    Formalism.MainNotions.TaylorLogMetric.taylor D (fun z => a * F z) α = a * Formalism.MainNotions.TaylorLogMetric.taylor D F α := by
  rw [ConjSeries.taylor_eq_coeff, ConjSeries.taylor_eq_coeff]
  have := taylorDir_smul (coordV D) a (an0 h)
  rw [show (fun z => a * F z) = a • F from rfl, this, MvPowerSeries.coeff_smul]
end GlobalTheory.ProdThetaConj

-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.ConjPair.taylor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:23:14.245428+00:00
-- url     : https://prove2.me/submissions/107ca7b1-1704-4889-97d4-e709ff34e33c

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
namespace ConjPair
theorem _root_.solution {F F' : VC D N N' → ℂ} (h : ConjPair D s F F') (α : Mono D N N') :
    s (Formalism.MainNotions.TaylorLogMetric.taylor D F α) = Formalism.MainNotions.TaylorLogMetric.taylor D F' α := by
  rw [ConjSeries.taylor_eq_coeff, ConjSeries.taylor_eq_coeff, ← h.2.2, MvPowerSeries.coeff_map]
end ConjPair
end GlobalTheory.ProdThetaConj

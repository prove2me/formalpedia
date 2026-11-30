-- Prove2me | solution 1 for GlobalTheory.ProdThetaConj.ConjPair.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:02:13.560676+00:00
-- url     : https://prove2.me/submissions/506d1b44-e118-4b22-bc91-e030edbd5345

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
import Theorems.hex_0d.hex_86.Thm_GlobalTheory_taylorDir_sum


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
theorem _root_.solution {κ : Type*} [Fintype κ] {F F' : κ → VC D N N' → ℂ}
    (h : ∀ i, ConjPair D s (F i) (F' i)) :
    ConjPair D s (fun z => ∑ i, F i z) (fun z => ∑ i, F' i z) := by
  refine ⟨Differentiable.fun_sum fun i _ => (h i).1, Differentiable.fun_sum fun i _ => (h i).2.1, ?_⟩
  rw [taylorDir_sum _ _ fun i _ => an0 (h i).1, taylorDir_sum _ _ fun i _ => an0 (h i).2.1, map_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).2.2
end ConjPair
end GlobalTheory.ProdThetaConj

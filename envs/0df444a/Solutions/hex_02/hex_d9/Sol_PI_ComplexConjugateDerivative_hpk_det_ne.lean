-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.hpk_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:33:17.755407+00:00
-- url     : https://prove2.me/submissions/95f4ad9a-978f-4d30-b028-3c60c0bf7e72

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_29.hex_19.Thm_PI_ComplexConjugateDerivative_hpk_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
namespace PI.ComplexConjugateDerivative
theorem _root_.solution : (Hpk k r).det ≠ 0 := by
  intro h
  have e := congrArg Matrix.det (hpk_mul_self (k := k) (r := r))
  rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at e
  exact zero_ne_one e
end PI.ComplexConjugateDerivative

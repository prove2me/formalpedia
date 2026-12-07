-- Prove2me | solution 2 for PI.AlgValsFin.W.toNNReal_exp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:05.783908+00:00
-- url     : https://prove2.me/submissions/5836fb30-8dc1-4198-a6aa-b890602dc59d

import Definitions.hex_5b.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_ClassSame
import Definitions.hex_da.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AlgebraicValuesFinite_FinprodNormEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open PI PI.AlgValsFin PI.AlgValsFin.W
variable {L : Type} [Field L] [NumberField L]
theorem solution {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp n) = e ^ n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

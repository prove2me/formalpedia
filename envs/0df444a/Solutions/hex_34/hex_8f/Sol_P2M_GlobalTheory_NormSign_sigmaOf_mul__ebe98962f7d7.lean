-- Prove2me | solution 1 for P2M_GlobalTheory_NormSign_sigmaOf_mul__ebe98962f7d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:19:04.314792+00:00
-- url     : https://prove2.me/submissions/c1fc1bd7-d268-4387-8ced-00cb2337b722

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign
namespace GlobalTheory.NormSign
theorem _root_.solution {R : Ranks} (H : Host R) (g g' : R.GG) (x : H.E) :
    H.sigmaOf (g * g') x = H.sigmaOf g (H.sigmaOf g' x) := by
  have : H.sigmaOf (g * g') = H.sigmaOf g * H.sigmaOf g' := map_mul (H.gal).symm g g'
  rw [this]; rfl
end GlobalTheory.NormSign

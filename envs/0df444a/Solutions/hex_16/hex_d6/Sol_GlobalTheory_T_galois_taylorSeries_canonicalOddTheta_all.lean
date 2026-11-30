-- Prove2me | solution 1 for GlobalTheory.T.galois_taylorSeries_canonicalOddTheta_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:58:23.089116+00:00
-- url     : https://prove2.me/submissions/48dbc6e3-f7a0-41da-9015-e742e18c2286

import Mathlib
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Theorems.hex_63.hex_79.Thm_GlobalTheory_SigmaConj_galSg_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, galSg D := by
  first | exact @GlobalTheory.SigmaConj.galSg_all | exact GlobalTheory.SigmaConj.galSg_all | (intros; apply GlobalTheory.SigmaConj.galSg_all <;> assumption)
end _root_.GlobalTheory.T

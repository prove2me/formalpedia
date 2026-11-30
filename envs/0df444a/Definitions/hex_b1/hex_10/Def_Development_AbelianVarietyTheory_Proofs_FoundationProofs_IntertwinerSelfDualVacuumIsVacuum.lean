-- Prove2me | Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T09:54:58.100049+00:00
-- url     : https://prove2.me/theorems/b110354d-444e-40a2-b256-0750e0c15408
-- title:
--   Intertwiner Self Dual Vacuum Is Vacuum
-- statement:
--   Definitions and structural lemmas for Intertwiner Self Dual Vacuum Is Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntertwinerSelfDualVacuumIsVacuum.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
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
noncomputable section
namespace GlobalTheory.VacuumMove
section Product
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
end Product
end GlobalTheory.VacuumMove



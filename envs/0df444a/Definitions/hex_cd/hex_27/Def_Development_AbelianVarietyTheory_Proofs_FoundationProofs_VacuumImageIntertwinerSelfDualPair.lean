-- Prove2me | Definitions.hex_cd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumImageIntertwinerSelfDualPair
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumImageIntertwinerSelfDualPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:54:55.058153+00:00
-- url     : https://prove2.me/theorems/cd2781e1-fd84-53aa-8baa-deca7a80a0cc
-- title:
--   Vacuum Image Intertwiner Self Dual Pair
-- statement:
--   Definitions and structural lemmas for Vacuum Image Intertwiner Self Dual Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/VacuumImageIntertwinerSelfDualPair.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExistStatement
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
namespace GlobalTheory.ArchFree.firstBasisVectorLike
open GlobalTheory.VacuumMove
end GlobalTheory.ArchFree.firstBasisVectorLike



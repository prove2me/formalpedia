-- Prove2me | Definitions.hex_53.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairCoordinateConjugatesBounded
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairCoordinateConjugatesBounded
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:08.878124+00:00
-- url     : https://prove2.me/theorems/53270e9e-f309-5fc6-84a5-48a4fedf13db
-- title:
--   Definite Theta Pair Coordinate Conjugates Bounded
-- statement:
--   Definitions and structural lemmas for Definite Theta Pair Coordinate Conjugates Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DefiniteThetaPairCoordinateConjugatesBounded.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_c4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPairCoordinatesConjugateBound
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLeStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_00.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateJetBoundVacuumTorsionTranslateStatement
import Definitions.hex_39.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TestVectorAdelicPairTranslatesMovedLatticeVacuumStatement
import Definitions.hex_ee.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumImageIntertwinerSelfDualPairStatement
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
namespace GlobalTheory.ArchFree.coord
end GlobalTheory.ArchFree.coord



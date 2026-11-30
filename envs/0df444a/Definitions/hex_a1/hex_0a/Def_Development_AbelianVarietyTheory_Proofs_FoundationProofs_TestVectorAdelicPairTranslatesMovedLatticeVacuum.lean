-- Prove2me | Definitions.hex_a1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TestVectorAdelicPairTranslatesMovedLatticeVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TestVectorAdelicPairTranslatesMovedLatticeVacuum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:15:12.028604+00:00
-- url     : https://prove2.me/theorems/a10ace97-fd33-48c3-a8cc-6bb4b11dea4d
-- title:
--   Test Vector Adelic Pair Translates Moved Lattice Vacuum
-- statement:
--   Definitions and structural lemmas for Test Vector Adelic Pair Translates Moved Lattice Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TestVectorAdelicPairTranslatesMovedLatticeVacuum.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansion
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPointStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairUnitModulusFactorStatement
import Theorems.hex_e1.hex_f3.Thm_GlobalTheory_ThetaLine_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.NormSum.Expand
open scoped BigOperators
noncomputable section
namespace GlobalTheory.ArchFree.expand
end GlobalTheory.ArchFree.expand



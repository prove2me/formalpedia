-- Prove2me | Definitions.hex_f0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ArchSt
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ArchSt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T03:18:11.473302+00:00
-- url     : https://prove2.me/theorems/f0e3a48e-95d3-587a-8a10-7be541200ab0
-- title:
--   Arch St
-- statement:
--   Definitions and structural lemmas for Arch St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ArchSt.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPairStatement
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
namespace GlobalTheory.ArchFree.st
end GlobalTheory.ArchFree.st



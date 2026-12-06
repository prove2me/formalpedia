-- Prove2me | Definitions.hex_29.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedUnipotentCompactExhaustion
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedUnipotentCompactExhaustion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:59:40.629515+00:00
-- url     : https://prove2.me/theorems/299cac68-51f6-5b02-88f6-6bad3b2d9615
-- title:
--   Closed Unipotent Compact Exhaustion
-- statement:
--   Definitions and structural lemmas for Closed Unipotent Compact Exhaustion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedUnipotentCompactExhaustion.lean

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_99.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUnipotentInCompactSubgroup
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.UnipExhaust
end GlobalTheory.CompanionTheory.UnipExhaust



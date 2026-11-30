-- Prove2me | Definitions.hex_84.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignedTranslationAddSelfDualLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignedTranslationAddSelfDualLattice
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:20.803274+00:00
-- url     : https://prove2.me/theorems/84b30bb5-df9b-5fdc-9f99-4988717d38c1
-- title:
--   Signed Translation Add Self Dual Lattice
-- statement:
--   Definitions and structural lemmas for Signed Translation Add Self Dual Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignedTranslationAddSelfDualLattice.lean

import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
namespace GlobalTheory.GalTheta
end GlobalTheory.GalTheta



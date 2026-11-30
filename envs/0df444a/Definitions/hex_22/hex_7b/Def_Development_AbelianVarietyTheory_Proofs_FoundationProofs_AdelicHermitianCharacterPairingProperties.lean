-- Prove2me | Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdelicHermitianCharacterPairingProperties
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdelicHermitianCharacterPairingProperties
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:28:24.961544+00:00
-- url     : https://prove2.me/theorems/227b8b5f-6054-580f-9f0a-ee466c5735a7
-- title:
--   Adelic Hermitian Character Pairing Properties
-- statement:
--   Definitions and structural lemmas for Adelic Hermitian Character Pairing Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AdelicHermitianCharacterPairingProperties.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActAApply
import Definitions.hex_13.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalPointsIntegralPointsMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.FinWeil
open scoped BigOperators
namespace GlobalTheory.FinWeil.GamAlg
end GlobalTheory.FinWeil.GamAlg



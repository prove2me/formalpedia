-- Prove2me | Definitions.hex_f0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountable
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsComplexEndomorphismEqOnCountable
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:54:28.495667+00:00
-- url     : https://prove2.me/theorems/f00e495f-bd2b-5a68-881a-45aa409007e4
-- title:
--   Exists Complex Endomorphism Eq On Countable
-- statement:
--   Definitions and structural lemmas for Exists Complex Endomorphism Eq On Countable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsComplexEndomorphismEqOnCountable.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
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



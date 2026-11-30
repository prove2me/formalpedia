-- Prove2me | Definitions.hex_ce.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateProductSigmaStarPowLatticeLaw
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateProductSigmaStarPowLatticeLaw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:08:42.8271+00:00
-- url     : https://prove2.me/theorems/ce5cfafc-3e3e-55a6-bfb2-2cbab6af1958
-- title:
--   Theta Translate Product Sigma Star Pow Lattice Law
-- statement:
--   Definitions and structural lemmas for Theta Translate Product Sigma Star Pow Lattice Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTranslateProductSigmaStarPowLatticeLaw.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_d3.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationCompEqCocycleMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
namespace GlobalTheory.ThetaLaw
open GlobalTheory.ThetaParam
end GlobalTheory.ThetaLaw



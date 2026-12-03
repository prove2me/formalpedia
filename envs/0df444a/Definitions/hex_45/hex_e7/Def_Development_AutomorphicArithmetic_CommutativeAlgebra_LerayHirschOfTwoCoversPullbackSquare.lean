-- Prove2me | Definitions.hex_45.hex_e7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfTwoCoversPullbackSquare
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfTwoCoversPullbackSquare
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:33:52.234697+00:00
-- url     : https://prove2.me/theorems/45e7061f-1639-552c-925d-0c38068c0675
-- title:
--   Leray Hirsch Of Two Covers Pullback Square
-- statement:
--   Definitions and structural lemmas for Leray Hirsch Of Two Covers Pullback Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LerayHirschOfTwoCoversPullbackSquare.lean

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_4d.hex_9d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PullCupPowEqCupPowPull
import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_27.hex_4a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfTwoElementCover
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_25.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductAssocStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow
namespace UpperTheory.ChaseS
variable {q : ℕ}
variable [NeZero q]
end UpperTheory.ChaseS



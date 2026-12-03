-- Prove2me | Definitions.hex_27.hex_4a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfTwoElementCover
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LerayHirschOfTwoElementCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T03:47:43.367381+00:00
-- url     : https://prove2.me/theorems/274aa5c1-5886-5c43-ac9e-266efc4e8a17
-- title:
--   Leray Hirsch Of Two Element Cover
-- statement:
--   Definitions and structural lemmas for Leray Hirsch Of Two Element Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LerayHirschOfTwoElementCover.lean

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_4d.hex_9d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PullCupPowEqCupPowPull
import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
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



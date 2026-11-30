-- Prove2me | Definitions.hex_f0.hex_b5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProductLevelwiseOfAlexanderWhitney
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ProductLevelwiseOfAlexanderWhitney
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:26.743525+00:00
-- url     : https://prove2.me/theorems/f0b583b0-0b2d-5cf6-9d7c-55ce1b531404
-- title:
--   Product Levelwise Of Alexander Whitney
-- statement:
--   Definitions and structural lemmas for Product Levelwise Of Alexander Whitney, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ProductLevelwiseOfAlexanderWhitney.lean

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_5f.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionRepresentingRelativeClass
import Definitions.hex_64.hex_fa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCupProductHomOfCocycleVanishingOnOpen
import Definitions.hex_58.hex_73.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductRealizesProductOfRepresentativ
import Definitions.hex_e4.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveIffTotalQuasiIsoOfTotalModels
import Definitions.hex_6f.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexBotTotalModel
import Definitions.hex_89.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
import Definitions.hex_56.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexIsAdmissible
import Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductLevelwiseCompat
import Definitions.hex_de.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalExactOfColumnExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd



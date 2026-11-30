-- Prove2me | Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDerivWeierstrassPHalfPeriodsDiscriminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDerivWeierstrassPHalfPeriodsDiscriminant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:24:50.526292+00:00
-- url     : https://prove2.me/theorems/98437b74-e87d-516f-b3cf-5d3386ef17c3
-- title:
--   Product Deriv Weierstrass PHalf Periods Discriminant
-- statement:
--   Definitions and structural lemmas for Product Deriv Weierstrass PHalf Periods Discriminant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDerivWeierstrassPHalfPeriodsDiscriminant.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_75.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicThreeRootsStatement
import Definitions.hex_72.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPAddHalfPeriodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
namespace GlobalTheory.CMModel
end GlobalTheory.CMModel



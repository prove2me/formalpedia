-- Prove2me | Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresSqMemStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresSqMemStable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T02:44:37.648775+00:00
-- url     : https://prove2.me/theorems/92b6f01f-2631-4b23-bca6-f7865b17a637
-- title:
--   Prod Deriv Weierstrass POver Squares Sq Mem Stable
-- statement:
--   Definitions and structural lemmas for Prod Deriv Weierstrass POver Squares Sq Mem Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdDerivWeierstrassPOverSquaresSqMemStable.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_9a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIntermediateFieldOfForallComplexAutFixedStatement
import Definitions.hex_cf.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresConjStatement
import Definitions.hex_31.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresNeZeroStatement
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



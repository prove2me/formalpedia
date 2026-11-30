-- Prove2me | Definitions.hex_3c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariableStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:25:52.731368+00:00
-- url     : https://prove2.me/theorems/3c5b5ad1-7e0f-55d4-bd35-6c956d290602
-- title:
--   Weierstrass Coeffs Integral Average Change Of Variable Statement
-- statement:
--   Definitions and structural lemmas for Weierstrass Coeffs Integral Average Change Of Variable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassCoeffsIntegralAverageChangeOfVariableStatement.lean

import Mathlib
import Definitions.hex_3b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariable
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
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



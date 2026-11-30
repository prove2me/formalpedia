-- Prove2me | Definitions.hex_b0.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPMulProdTranslateKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivWeierstrassPMulProdTranslateKernel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:07.999937+00:00
-- url     : https://prove2.me/theorems/b031a849-4314-50a9-a58e-444fa02f1a38
-- title:
--   Deriv Weierstrass PMul Prod Translate Kernel
-- statement:
--   Definitions and structural lemmas for Deriv Weierstrass PMul Prod Translate Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivWeierstrassPMulProdTranslateKernel.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_58.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoCubeMulDerivWeierstrassPNegTwoStatement
import Definitions.hex_09.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfOddEllipticOfTendstoStatement
import Definitions.hex_ee.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdKernelMultiplierTranslateNegStatement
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



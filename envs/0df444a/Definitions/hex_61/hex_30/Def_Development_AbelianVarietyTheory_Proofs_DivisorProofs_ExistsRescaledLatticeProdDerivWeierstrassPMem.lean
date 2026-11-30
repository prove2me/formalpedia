-- Prove2me | Definitions.hex_61.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLatticeProdDerivWeierstrassPMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLatticeProdDerivWeierstrassPMem
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:02:12.614557+00:00
-- url     : https://prove2.me/theorems/61304c41-13d8-5435-ab42-5996f914d499
-- title:
--   Exists Rescaled Lattice Prod Deriv Weierstrass PMem
-- statement:
--   Definitions and structural lemmas for Exists Rescaled Lattice Prod Deriv Weierstrass PMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRescaledLatticeProdDerivWeierstrassPMem.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_5a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledPeriodPairInvariantsStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSqModPrimeStatement
import Definitions.hex_31.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresNeZeroStatement
import Definitions.hex_3a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPOverSquaresSqMemStableStatement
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



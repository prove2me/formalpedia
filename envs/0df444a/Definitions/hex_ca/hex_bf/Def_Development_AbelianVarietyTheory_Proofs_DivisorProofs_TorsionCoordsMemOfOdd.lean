-- Prove2me | Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordsMemOfOdd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordsMemOfOdd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T01:16:48.869065+00:00
-- url     : https://prove2.me/theorems/cabfc390-1175-5cf2-b855-6f677d4412ad
-- title:
--   Torsion Coords Mem Of Odd
-- statement:
--   Definitions and structural lemmas for Torsion Coords Mem Of Odd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionCoordsMemOfOdd.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPTwoMulMulSqStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionWeierstrassPMemValuationSubringStatement
import Definitions.hex_ab.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfDuplicationEqStatement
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



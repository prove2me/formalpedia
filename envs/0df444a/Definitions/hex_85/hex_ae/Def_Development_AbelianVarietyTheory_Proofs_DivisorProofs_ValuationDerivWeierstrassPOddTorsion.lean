-- Prove2me | Definitions.hex_85.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDerivWeierstrassPOddTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDerivWeierstrassPOddTorsion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:43.869911+00:00
-- url     : https://prove2.me/theorems/85aef6d6-1696-5d8b-acf2-be95115de434
-- title:
--   Valuation Deriv Weierstrass POdd Torsion
-- statement:
--   Definitions and structural lemmas for Valuation Deriv Weierstrass POdd Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationDerivWeierstrassPOddTorsion.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionWeierstrassPMemValuationSubringStatement
import Definitions.hex_6f.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDerivWeierstrassPKerRepsPowFourMulStatement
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
namespace GlobalTheory
end GlobalTheory



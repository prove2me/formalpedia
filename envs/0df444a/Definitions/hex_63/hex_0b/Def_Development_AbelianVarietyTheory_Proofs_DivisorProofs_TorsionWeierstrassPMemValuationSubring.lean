-- Prove2me | Definitions.hex_63.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionWeierstrassPMemValuationSubring
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionWeierstrassPMemValuationSubring
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T00:55:59.012791+00:00
-- url     : https://prove2.me/theorems/630b60c0-6610-566c-9048-b6d29f455ea2
-- title:
--   Torsion Weierstrass PMem Valuation Subring
-- statement:
--   Definitions and structural lemmas for Torsion Weierstrass PMem Valuation Subring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionWeierstrassPMemValuationSubring.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ef.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionNonrealMultiplier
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
namespace GlobalTheory.CMModel.TorsMemVal
end GlobalTheory.CMModel.TorsMemVal



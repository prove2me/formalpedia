-- Prove2me | Definitions.hex_fe.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSqModPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSqModPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T01:15:58.353749+00:00
-- url     : https://prove2.me/theorems/feed6a5e-206c-5f52-b88b-b1582611e668
-- title:
--   Card Sq Mod Prime
-- statement:
--   Definitions and structural lemmas for Card Sq Mod Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardSqModPrime.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_ec.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroSquaresSumEquivIcoModFourStatement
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



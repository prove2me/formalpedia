-- Prove2me | Definitions.hex_ba.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeValuationEqDiscriminant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubeValuationEqDiscriminant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T02:49:55.973443+00:00
-- url     : https://prove2.me/theorems/ba6717e0-4427-56dc-9282-23f7b2a4ccdc
-- title:
--   Exists Cube Valuation Eq Discriminant
-- statement:
--   Definitions and structural lemmas for Exists Cube Valuation Eq Discriminant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubeValuationEqDiscriminant.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_1e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisStableTorsionFamilyKerStatement
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticePointsSymmetricMemStatement
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassPSubTwoMulUnitStatement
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



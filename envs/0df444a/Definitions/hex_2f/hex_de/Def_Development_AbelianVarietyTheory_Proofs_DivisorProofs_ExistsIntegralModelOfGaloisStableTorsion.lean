-- Prove2me | Definitions.hex_2f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralModelOfGaloisStableTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralModelOfGaloisStableTorsion
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T02:31:57.962452+00:00
-- url     : https://prove2.me/theorems/2fdede9d-7cf2-5c3c-845e-da74036bb8e2
-- title:
--   Exists Integral Model Of Galois Stable Torsion
-- statement:
--   Definitions and structural lemmas for Exists Integral Model Of Galois Stable Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralModelOfGaloisStableTorsion.lean

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_3c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassCoeffsIntegralAverageChangeOfVariableStatement
import Definitions.hex_fc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntVVariableChangeStatement
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJOfNonrealMultiplierStatement
import Definitions.hex_1b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticePointsSymmetricMemStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCoordsMemOfOddStatement
import Definitions.hex_f8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDerivWeierstrassPOddTorsionStatement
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



-- Prove2me | Definitions.hex_28.hex_04.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CasimirUnitaryGroupActsByScalarSmoothVectors
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_CasimirUnitaryGroupActsByScalarSmoothVectors
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:40:36.199118+00:00
-- url     : https://prove2.me/theorems/28045e3b-88b6-5623-8445-64b2dfeeb1fc
-- title:
--   Casimir Unitary Group Acts By Scalar Smooth Vectors
-- statement:
--   Definitions and structural lemmas for Casimir Unitary Group Acts By Scalar Smooth Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CasimirUnitaryGroupActsByScalarSmoothVectors.lean

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebraStatement
import Definitions.hex_a0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CasimirDifferenceOperatorEquivariantStatement
import Definitions.hex_39.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSmoothEigenvectorCasimirDifferenceOperatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.TypeSum.CasBasis
end GlobalTheory.TypeSum.CasBasis
end



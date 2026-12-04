-- Prove2me | Definitions.hex_8e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSurjectionCechDescentTateTwist
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:59:15.856639+00:00
-- url     : https://prove2.me/theorems/8ef0e923-de1c-5f38-aab0-397c27a5497c
-- title:
--   Integral Surjection Cech Descent Tate Twist
-- statement:
--   Definitions and structural lemmas for Integral Surjection Cech Descent Tate Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSurjectionCechDescentTateTwist.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_77.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfStalkwiseBaseChangeStatement
import Definitions.hex_7b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAugEqvOfIsIntegralHomOfStrictlyHenselianStatement
import Definitions.hex_2f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCechNerveAugmentationIsoStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechLevelRepresentableStatement
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyEquivalenceBasicPropertiesStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
namespace GlobalTheory.EtC
end GlobalTheory.EtC



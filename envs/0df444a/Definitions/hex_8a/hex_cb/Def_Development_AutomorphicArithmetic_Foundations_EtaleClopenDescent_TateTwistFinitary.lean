-- Prove2me | Definitions.hex_8a.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistFinitary
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_TateTwistFinitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:10.393326+00:00
-- url     : https://prove2.me/theorems/8acb354c-4078-5e43-be2a-ceac22ea0691
-- title:
--   Tate Twist Finitary
-- statement:
--   Definitions and structural lemmas for Tate Twist Finitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/TateTwistFinitary.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitaryStatement
import Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistRingFunctorPreservesFilteredColimitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC



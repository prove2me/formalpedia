-- Prove2me | Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistCohomologyCommutesWithFilteredColimits
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_TwistCohomologyCommutesWithFilteredColimits
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:48:11.519422+00:00
-- url     : https://prove2.me/theorems/cb3eb790-c316-51a9-ae93-60a91b4ead91
-- title:
--   Twist Cohomology Commutes With Filtered Colimits
-- statement:
--   Definitions and structural lemmas for Twist Cohomology Commutes With Filtered Colimits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TwistCohomologyCommutesWithFilteredColimits.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFilteredColimitRingsFinitaryStatement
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC



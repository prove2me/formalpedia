-- Prove2me | Definitions.hex_b7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceSubgroupMemLevelTwistPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceSubgroupMemLevelTwistPrimeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:56:53.226412+00:00
-- url     : https://prove2.me/theorems/b7cad5e5-0120-5d2c-a473-2ca2788346a6
-- title:
--   Principal Congruence Subgroup Mem Level Twist Prime Statement
-- statement:
--   Definitions and structural lemmas for Principal Congruence Subgroup Mem Level Twist Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrincipalCongruenceSubgroupMemLevelTwistPrimeStatement.lean

import Mathlib
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceSubgroupMemLevelTwistPrime
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory.TopStep



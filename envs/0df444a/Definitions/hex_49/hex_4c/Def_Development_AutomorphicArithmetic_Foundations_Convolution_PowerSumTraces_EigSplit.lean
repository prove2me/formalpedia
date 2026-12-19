-- Prove2me | Definitions.hex_49.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSplit
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:37:24.759402+00:00
-- url     : https://prove2.me/theorems/494c1574-7b57-566d-8560-0f5318bb1fb6
-- title:
--   Eig Split
-- statement:
--   Definitions and structural lemmas for Eig Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/EigSplit.lean

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_52.hex_b9.Def_Development_AutomorphicArithmetic_TwistedTraces_CfcApplyOfEigenvector
import Definitions.hex_32.hex_c5.Def_Development_AutomorphicArithmetic_TwistedTraces_EigInFiniteAboveOfIsCompactOperator
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsHilbertBasisPrjEigenvectorsOfIsCompactOper
import Definitions.hex_e1.hex_c9.Def_Development_AutomorphicArithmetic_TwistedTraces_NormTraceCompLeMulTraceNorm
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicArithmetic_TwistedTraces_TrOnSubSumEqTraceCompCompression
import Definitions.hex_7c.hex_5a.Def_Development_AutomorphicArithmetic_TwistedTraces_PrjEigInOfEigenvectorPrj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C



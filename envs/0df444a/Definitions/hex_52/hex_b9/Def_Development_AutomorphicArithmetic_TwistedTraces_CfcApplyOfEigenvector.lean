-- Prove2me | Definitions.hex_52.hex_b9.Def_Development_AutomorphicArithmetic_TwistedTraces_CfcApplyOfEigenvector
-- name    : Development_AutomorphicArithmetic_TwistedTraces_CfcApplyOfEigenvector
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:33:43.419197+00:00
-- url     : https://prove2.me/theorems/52b9a68d-3748-5ca6-99e7-1c8609982339
-- title:
--   Cfc Apply Of Eigenvector
-- statement:
--   Definitions and structural lemmas for Cfc Apply Of Eigenvector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/CfcApplyOfEigenvector.lean

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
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



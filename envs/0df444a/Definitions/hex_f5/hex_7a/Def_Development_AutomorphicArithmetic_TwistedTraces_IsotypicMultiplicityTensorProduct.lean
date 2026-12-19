-- Prove2me | Definitions.hex_f5.hex_7a.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicMultiplicityTensorProduct
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IsotypicMultiplicityTensorProduct
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:14:05.530749+00:00
-- url     : https://prove2.me/theorems/f57a6abf-a6d1-5385-83de-106c8fa6aa0a
-- title:
--   Isotypic Multiplicity Tensor Product
-- statement:
--   Definitions and structural lemmas for Isotypic Multiplicity Tensor Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IsotypicMultiplicityTensorProduct.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_cb.hex_e4.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsCompactOpenFamilyInfFixedNeBot
import Definitions.hex_54.hex_50.Def_Development_AutomorphicArithmetic_TwistedTraces_TrOnRestrictAndEqOfMapsInto
import Definitions.hex_a3.hex_99.Def_Development_AutomorphicArithmetic_TwistedTraces_LeClosureSpanAllOfCommutingUnitaryReps
import Definitions.hex_7f.hex_f0.Def_Development_AutomorphicArithmetic_TwistedTraces_MemFixedVectorsOfProductOfCompactOpen
import Definitions.hex_40.hex_ab.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicComponentProductOfSmoothReps
import Definitions.hex_f7.hex_a7.Def_Development_AutomorphicArithmetic_TwistedTraces_TwistedIntertwinerFixedVectorsOfIrreducible
import Definitions.hex_62.hex_4f.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicIntersectionProductEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf



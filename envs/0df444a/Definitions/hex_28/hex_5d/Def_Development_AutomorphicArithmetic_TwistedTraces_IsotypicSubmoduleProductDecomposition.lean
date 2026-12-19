-- Prove2me | Definitions.hex_28.hex_5d.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicSubmoduleProductDecomposition
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IsotypicSubmoduleProductDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:07:07.752309+00:00
-- url     : https://prove2.me/theorems/285d363d-5e12-5ac4-b00d-89712fda5ad9
-- title:
--   Isotypic Submodule Product Decomposition
-- statement:
--   Definitions and structural lemmas for Isotypic Submodule Product Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IsotypicSubmoduleProductDecomposition.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
import Definitions.hex_7f.hex_f0.Def_Development_AutomorphicArithmetic_TwistedTraces_MemFixedVectorsOfProductOfCompactOpen
import Definitions.hex_67.hex_8c.Def_Development_AutomorphicArithmetic_TwistedTraces_FixedProjectionInvariantAndCommutingReps
import Definitions.hex_06.hex_18.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicProjectionProductCommute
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



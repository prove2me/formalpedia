-- Prove2me | Definitions.hex_eb.hex_8f.Def_Development_AutomorphicArithmetic_TwistedTraces_IsotypicSubspaceProductClosed
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IsotypicSubspaceProductClosed
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:00:50.878108+00:00
-- url     : https://prove2.me/theorems/eb8f423d-91e3-508e-ad6c-8364d49be42a
-- title:
--   Isotypic Subspace Product Closed
-- statement:
--   Definitions and structural lemmas for Isotypic Subspace Product Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IsotypicSubspaceProductClosed.lean

import Definitions.hex_b6.hex_5a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocUApply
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



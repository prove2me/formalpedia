-- Prove2me | Definitions.hex_8d.hex_38.Def_Development_AutomorphicArithmetic_TwistedTraces_TraceRestrictEqOfHasFinTrace
-- name    : Development_AutomorphicArithmetic_TwistedTraces_TraceRestrictEqOfHasFinTrace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:00:34.49321+00:00
-- url     : https://prove2.me/theorems/8d383abf-4f20-5ef8-ac52-9555d3071024
-- title:
--   Trace Restrict Eq Of Has Fin Trace
-- statement:
--   Definitions and structural lemmas for Trace Restrict Eq Of Has Fin Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/TraceRestrictEqOfHasFinTrace.lean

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



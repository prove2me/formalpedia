-- Prove2me | Definitions.hex_1f.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursBasics
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursBasics
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:02:27.908805+00:00
-- url     : https://prove2.me/theorems/1f9b67bb-21b1-53e3-be00-8da70dc48418
-- title:
--   Occurs Basics
-- statement:
--   Definitions and structural lemmas for Occurs Basics, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/OccursBasics.lean

import Definitions.hex_78.hex_54.Def_Development_WeilBound_CuspidalAdmissibility_OccursIff
import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C



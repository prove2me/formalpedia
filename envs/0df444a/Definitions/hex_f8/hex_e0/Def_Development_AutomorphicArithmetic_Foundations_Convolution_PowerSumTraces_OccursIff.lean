-- Prove2me | Definitions.hex_f8.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursIff
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:57:56.824157+00:00
-- url     : https://prove2.me/theorems/f8e04d72-8f2f-5870-bd31-f8bcb6658c63
-- title:
--   Occurs Iff
-- statement:
--   Definitions and structural lemmas for Occurs Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/OccursIff.lean

import Definitions.hex_6a.hex_44.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactor
import Definitions.hex_1f.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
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



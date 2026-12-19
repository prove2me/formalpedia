-- Prove2me | Definitions.hex_7a.hex_42.Def_Development_AutomorphicArithmetic_TwistedTraces_IwahoriCompactOpenAndIwCosetIndicatorTest
-- name    : Development_AutomorphicArithmetic_TwistedTraces_IwahoriCompactOpenAndIwCosetIndicatorTest
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:02:50.400382+00:00
-- url     : https://prove2.me/theorems/7a4273ea-a86a-5d75-87ba-0e81cd762db4
-- title:
--   Iwahori Compact Open And Iw Coset Indicator Test
-- statement:
--   Definitions and structural lemmas for Iwahori Compact Open And Iw Coset Indicator Test, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/IwahoriCompactOpenAndIwCosetIndicatorTest.lean

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C
open scoped Pointwise



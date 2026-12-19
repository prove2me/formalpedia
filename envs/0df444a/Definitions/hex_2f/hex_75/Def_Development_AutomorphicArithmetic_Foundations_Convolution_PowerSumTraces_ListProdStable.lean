-- Prove2me | Definitions.hex_2f.hex_75.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_ListProdStable
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_ListProdStable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:29:38.186529+00:00
-- url     : https://prove2.me/theorems/2f75902e-a191-5dd6-a612-9ce5a475a8dd
-- title:
--   List Prod Stable
-- statement:
--   Definitions and structural lemmas for List Prod Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/ListProdStable.lean

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_e3.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandFactorAlt
import Definitions.hex_5b.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OlocEx
import Definitions.hex_e8.hex_08.Def_Development_AutomorphicArithmetic_TwistedTraces_UiwPowCompEqOfAntitone
import Definitions.hex_7a.hex_42.Def_Development_AutomorphicArithmetic_TwistedTraces_IwahoriCompactOpenAndIwCosetIndicatorTest
import Definitions.hex_0f.hex_87.Def_Development_AutomorphicArithmetic_TwistedTraces_EigenspaceCompLevelProjectionEqInfFixed
import Definitions.hex_9f.hex_df.Def_Development_AutomorphicArithmetic_TwistedTraces_EigenspaceInfSphericalLeClosedInvariant
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicArithmetic_TwistedTraces_TrOnEqMulOfEqSmulOnSubspace
import Definitions.hex_f1.hex_c1.Def_Development_AutomorphicArithmetic_TwistedTraces_LocalHeckeOperatorMemOfClosedInvariant
import Definitions.hex_04.hex_b5.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsPosConstProdLocalHeckeOperators
import Definitions.hex_55.hex_2c.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalEigenspaceInfFixedCompactOpen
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
open scoped Classical



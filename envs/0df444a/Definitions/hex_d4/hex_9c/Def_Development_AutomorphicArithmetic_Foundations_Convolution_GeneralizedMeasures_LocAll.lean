-- Prove2me | Definitions.hex_d4.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_LocAll
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_LocAll
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T01:15:05.007271+00:00
-- url     : https://prove2.me/theorems/d49c45d5-5c07-5429-9902-2d82b4454f44
-- title:
--   Loc All
-- statement:
--   Definitions and structural lemmas for Loc All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/LocAll.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_5d.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_LocHeckeInert
import Definitions.hex_c3.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_LocHeckeSplit
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
import Definitions.hex_54.hex_23.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_PolyMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
namespace UpperTheory.ConvolutionTheory.GM.LocalAllPlaces
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end UpperTheory.ConvolutionTheory.GM.LocalAllPlaces



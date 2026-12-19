-- Prove2me | Definitions.hex_de.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_DMOne
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_DMOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:18:15.106979+00:00
-- url     : https://prove2.me/theorems/de2dc666-50b1-53c7-ae74-15f42270dab8
-- title:
--   DMOne
-- statement:
--   Definitions and structural lemmas for DMOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SplitEigenfunctions/DMOne.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_ea.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_SzLaws
import Definitions.hex_78.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_UnitsCpt
import Definitions.hex_9c.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ContinuousPrN
import Definitions.hex_8b.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_Vol
import Definitions.hex_a2.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_Iwa
import Definitions.hex_2e.hex_2f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_ThMeas
import Definitions.hex_1e.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_ImportsRest
import Definitions.hex_85.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_UnitsCpt
import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
end UpperTheory.ConvolutionTheory.RankTwoDescent



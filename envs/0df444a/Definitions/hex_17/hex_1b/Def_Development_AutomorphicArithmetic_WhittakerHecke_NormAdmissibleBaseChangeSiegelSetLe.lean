-- Prove2me | Definitions.hex_17.hex_1b.Def_Development_AutomorphicArithmetic_WhittakerHecke_NormAdmissibleBaseChangeSiegelSetLe
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_NormAdmissibleBaseChangeSiegelSetLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:53:42.256935+00:00
-- url     : https://prove2.me/theorems/171bc549-9ba4-5989-986c-1b85bbfc1b72
-- title:
--   Norm Admissible Base Change Siegel Set Le
-- statement:
--   Definitions and structural lemmas for Norm Admissible Base Change Siegel Set Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/NormAdmissibleBaseChangeSiegelSetLe.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_a2.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_BddInt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
namespace UpperTheory.EmbeddingGeneralLinear
variable {E : Type} [Field E] [NumberField E]
end UpperTheory.EmbeddingGeneralLinear



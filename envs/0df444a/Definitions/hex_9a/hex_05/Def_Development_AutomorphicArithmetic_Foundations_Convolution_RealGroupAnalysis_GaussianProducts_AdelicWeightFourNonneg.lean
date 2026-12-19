-- Prove2me | Definitions.hex_9a.hex_05.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_AdelicWeightFourNonneg
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_AdelicWeightFourNonneg
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:58:45.065652+00:00
-- url     : https://prove2.me/theorems/9a054350-dc30-5efa-9b1b-26bc9ae27967
-- title:
--   Adelic Weight Four Nonneg
-- statement:
--   Definitions and structural lemmas for Adelic Weight Four Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/AdelicWeightFourNonneg.lean

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_fd.hex_55.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CoefBd
import Definitions.hex_15.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_HatLin
import Definitions.hex_e0.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_WeilRepresentation_FockSt
import Definitions.hex_3c.hex_14.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ReductionDomains_KkCpt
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical ENNReal nonZeroDivisors
namespace UpperTheory.ConvolutionTheory.R2.G
variable {F : Type} [Field F] [NumberField F]
end UpperTheory.ConvolutionTheory.R2.G



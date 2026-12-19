-- Prove2me | Definitions.hex_99.hex_37.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CoordinateEmbedNormZero
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CoordinateEmbedNormZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:47:01.396189+00:00
-- url     : https://prove2.me/theorems/99377238-101c-50aa-bb21-656ecaec24c3
-- title:
--   Coordinate Embed Norm Zero
-- statement:
--   Definitions and structural lemmas for Coordinate Embed Norm Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/CoordinateEmbedNormZero.lean

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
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
open scoped GroundTheory.Global.AdeleBaseChange
namespace UpperTheory.ConvolutionTheory.R2.G.similitudePositivity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E)
local notation "ι" => AdeleBaseChange.adeleMap F E
local notation "BB" => AdeleBaseChange.adeleBasis (K := F) (L := E) (Dat.b D)
variable [IsTotallyReal F]
end UpperTheory.ConvolutionTheory.R2.G.similitudePositivity



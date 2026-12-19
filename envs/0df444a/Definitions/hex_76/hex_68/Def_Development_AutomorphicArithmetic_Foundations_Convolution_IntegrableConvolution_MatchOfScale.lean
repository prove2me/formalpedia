-- Prove2me | Definitions.hex_76.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchOfScale
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchOfScale
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:58:58.577697+00:00
-- url     : https://prove2.me/theorems/7668d09e-f9d1-5c4e-8892-f13196d8f5c0
-- title:
--   Match Of Scale
-- statement:
--   Definitions and structural lemmas for Match Of Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/MatchOfScale.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
import Definitions.hex_4a.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchProd
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.L1
open scoped ENNReal
namespace UpperTheory.ConvolutionTheory.L1.CosetQuotientIntegrals
section Grp
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
end Grp
section Quot
end Quot
section Coset
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end Coset
end UpperTheory.ConvolutionTheory.L1.CosetQuotientIntegrals



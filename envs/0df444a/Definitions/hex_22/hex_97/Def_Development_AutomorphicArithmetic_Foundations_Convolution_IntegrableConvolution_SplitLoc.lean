-- Prove2me | Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:45:59.492151+00:00
-- url     : https://prove2.me/theorems/22979652-36d3-5118-aba2-147576161358
-- title:
--   Split Loc
-- statement:
--   Definitions and structural lemmas for Split Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SplitLoc.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo
namespace UpperTheory.ConvolutionTheory.L1
section Unif
variable (A : Type*) [Field A] [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A]
end Unif
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : Pl F) (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver v.asIdeal]
variable (n : ℕ)
end Main
end UpperTheory.ConvolutionTheory.L1



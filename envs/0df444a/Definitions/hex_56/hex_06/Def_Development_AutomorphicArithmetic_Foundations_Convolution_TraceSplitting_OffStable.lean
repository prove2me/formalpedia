-- Prove2me | Definitions.hex_56.hex_06.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_OffStable
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_OffStable
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:19:53.186588+00:00
-- url     : https://prove2.me/theorems/560683c4-2e7e-5f6d-a8c9-6dc732fc9d93
-- title:
--   Off Stable
-- statement:
--   Definitions and structural lemmas for Off Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/OffStable.lean

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_b0.hex_20.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_FinSplit
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel
open GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.T
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {w u : HeightOneSpectrum (𝓞 E)} (φ : w.adicCompletion E →+* u.adicCompletion E)
end
end UpperTheory.ConvolutionTheory.T



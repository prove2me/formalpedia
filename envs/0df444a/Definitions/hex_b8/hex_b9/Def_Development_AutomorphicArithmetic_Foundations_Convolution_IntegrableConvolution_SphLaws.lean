-- Prove2me | Definitions.hex_b8.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphLaws
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphLaws
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:49:28.030242+00:00
-- url     : https://prove2.me/theorems/b8b92445-2210-5b22-aed5-d0eee263fb72
-- title:
--   Sph Laws
-- statement:
--   Definitions and structural lemmas for Sph Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/SphLaws.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_f4.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SphIso
import Definitions.hex_4e.hex_d5.Def_GroundTheory_AutomorphicForms_CompactFormulaCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain ValuativeRel
open GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo
namespace UpperTheory.ConvolutionTheory.L1
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : HeightOneSpectrum (𝓞 K)}
end UpperTheory.ConvolutionTheory.L1
open UpperTheory.ConvolutionTheory.L1



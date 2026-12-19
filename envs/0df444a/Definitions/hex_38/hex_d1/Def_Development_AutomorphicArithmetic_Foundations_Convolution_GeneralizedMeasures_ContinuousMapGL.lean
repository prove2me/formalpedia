-- Prove2me | Definitions.hex_38.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:15.619914+00:00
-- url     : https://prove2.me/theorems/38d14f80-d8b3-5a46-ba26-bb7871e13d56
-- title:
--   Continuous Map GL
-- statement:
--   Definitions and structural lemmas for Continuous Map GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/ContinuousMapGL.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_aa.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensApply
import Definitions.hex_6b.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_AvgTens
import Definitions.hex_62.hex_af.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsLCProd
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
open scoped RestrictedProduct
namespace UpperTheory.ConvolutionTheory.GM.CompactClopenAverage
section Gen
end Gen
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
noncomputable def pv (v : Pl F) (x : AdelicGLn.FiniteAdelicGL E n) : GL (Fin n) (CompletionsOver E v) :=
  mapGL n (atFin v) (finEmb E n x)
def U (S : Finset (Pl F)) : Set (AdelicGLn.FiniteAdelicGL E n) :=
  {x | ∀ w : Pl E, w.under (𝓞 F) ∉ S →
    AdelicGLn.finiteRestrictedEquiv E n x w ∈ GLnLocal.integralGL (w.adicCompletion E) n}
end Main
end UpperTheory.ConvolutionTheory.GM.CompactClopenAverage



-- Prove2me | Definitions.hex_b6.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalEquiv
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalEquiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:02:56.36552+00:00
-- url     : https://prove2.me/theorems/b6cf6482-ee5f-5bdd-8851-d0bbd714268d
-- title:
--   Gal Equiv
-- statement:
--   Definitions and structural lemmas for Gal Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalEquiv.lean

import Definitions.hex_3f.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdBasic
import Definitions.hex_1c.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdNormOne
import Definitions.hex_59.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AutOrder
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Theorems.hex_95.hex_7d.Thm_UpperTheory_ConvolutionTheory_K_adNormOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace
noncomputable def resMap (K : Type) [Field K] [NumberField K] (n : ℕ) (σ : K ≃+* K) (g : G1 K n) :
    G1 K n :=
  ⟨Matrix.GeneralLinearGroup.map (Formalism.L2.Host.CT.adMap σ) (g : AdelicGLn.AdelicGL K n),
    (UpperTheory.ConvolutionTheory.K.adNormOne K n σ g).1.2 g.2⟩



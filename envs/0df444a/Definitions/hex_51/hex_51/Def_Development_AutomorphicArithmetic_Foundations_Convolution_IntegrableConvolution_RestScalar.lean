-- Prove2me | Definitions.hex_51.hex_51.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_RestScalar
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_RestScalar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:06:01.004148+00:00
-- url     : https://prove2.me/theorems/5151e005-4f03-5eb7-97ca-c5bffea1200b
-- title:
--   Rest Scalar
-- statement:
--   Definitions and structural lemmas for Rest Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/RestScalar.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory
namespace UpperTheory.ConvolutionTheory.L1
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tr (T : Finset (Pl K)) (h : AdelicGLn.FiniteAdelicGL K n) : AdelicGLn.FiniteAdelicGL K n :=
  (AdelicGLn.finiteRestrictedEquiv K n).symm (AdelicGLn.truncate T (AdelicGLn.finiteRestrictedEquiv K n h))
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
end
end UpperTheory.ConvolutionTheory.L1



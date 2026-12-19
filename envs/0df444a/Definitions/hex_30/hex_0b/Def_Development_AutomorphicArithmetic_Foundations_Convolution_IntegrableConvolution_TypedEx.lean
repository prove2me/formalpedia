-- Prove2me | Definitions.hex_30.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TypedEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TypedEx
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:04:51.588389+00:00
-- url     : https://prove2.me/theorems/300b33c9-0eb1-5d19-9c2f-595290dbbb8b
-- title:
--   Typed Ex
-- statement:
--   Definitions and structural lemmas for Typed Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TypedEx.lean

import Mathlib
import Definitions.hex_dc.hex_0d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensFactor
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_19.hex_e9.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_FixedOpen
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
section Abs
variable {G L H : Type} [Group G] [TopologicalSpace G] [Group L] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
end Abs
section Conc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev phi (w : Pl K) : Gw n w →* normOneGL K n :=
  (MultiplicityOne.finProj K n).comp (AdelicGLn.localEmbedding w)
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
end Conc
end UpperTheory.ConvolutionTheory.L1



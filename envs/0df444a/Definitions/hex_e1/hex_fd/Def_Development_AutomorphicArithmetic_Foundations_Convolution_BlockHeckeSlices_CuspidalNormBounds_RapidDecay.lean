-- Prove2me | Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T00:47:33.180591+00:00
-- url     : https://prove2.me/theorems/e1fda36c-7355-5391-b686-dd6f2e9157e2
-- title:
--   Rapid Decay
-- statement:
--   Definitions and structural lemmas for Rapid Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/RapidDecay.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.ConvolutionTheory.BW
section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
structure Good (φ : AdelicGLn.AdelicGL K n → ℂ) : Prop where
  sm : φ ∈ archSmooth K n
  cont : Continuous φ
  left : IsLeftInvariant φ
  lev : ∃ U : OpenSubgroup (AdelicGLn.FiniteAdelicGL K n), ∀ g, ∀ u ∈ U, φ (g * finEmb K n u) = φ g
  gr : ∃ N : ℕ, ∀ u : UEnv K n, HasGrowth (uAction u ⟨φ, sm⟩ : AdelicGLn.AdelicGL K n → ℂ) N
  cusp : IsCuspidal φ
end
end UpperTheory.ConvolutionTheory.BW



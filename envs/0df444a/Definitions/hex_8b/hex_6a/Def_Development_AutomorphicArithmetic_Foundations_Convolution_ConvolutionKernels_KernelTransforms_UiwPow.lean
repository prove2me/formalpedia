-- Prove2me | Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:43:22.639332+00:00
-- url     : https://prove2.me/theorems/8b6ae6aa-58b4-5989-855e-5fdd6c8dbe38
-- title:
--   Uiw Pow
-- statement:
--   Definitions and structural lemmas for Uiw Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KernelTransforms/UiwPow.lean

import Definitions.hex_82.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TensFun
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_7b.hex_df.Def_GroundTheory_AutomorphicForms_CuspidalAdmissible
import Theorems.hex_b9.hex_f0.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_id
import Theorems.hex_5b.hex_5a.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped TensorProduct InnerProductSpace ComplexConjugate Pointwise
section Abstract
variable {G : Type*} [Group G]
structure Dom (J B : Subgroup G) (L : Set G) (x : G) : Prop where
  inB : x ∈ B
  up : ∀ b ∈ J, b ∈ B → x * b * x⁻¹ ∈ J
  low : ∀ z ∈ L, x⁻¹ * z * x ∈ J
def Fac (J B : Subgroup G) (L : Set G) : Prop :=
  ∀ k ∈ J, ∃ b ∈ J, b ∈ B ∧ ∃ z ∈ L, k = b * z
abbrev Cs (J : Subgroup G) (x : G) : Set (G ⧸ J) :=
  {c | ∃ k ∈ J, c = QuotientGroup.mk (k * x)}
variable {J B : Subgroup G} {L : Set G} {x y : G}
end Abstract
section Conc
open Parabolic Cartan Iwasawa GLnLocal ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
abbrev Lw (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : Set (GL (Fin n) F) :=
  ((iwahori F n ⊓ oppositeUnipotentRadical F n (id : Fin n → Fin n) : Subgroup _) : Set _)
end Conc
section Op
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
  (w : Pl K)
end Op



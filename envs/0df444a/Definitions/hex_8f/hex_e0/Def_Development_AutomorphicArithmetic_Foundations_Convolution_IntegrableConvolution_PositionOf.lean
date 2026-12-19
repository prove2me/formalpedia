-- Prove2me | Definitions.hex_8f.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PositionOf
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PositionOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:40:55.378767+00:00
-- url     : https://prove2.me/theorems/8fe06afb-ff29-5ec3-b918-1e9bd7d11b93
-- title:
--   Position Of
-- statement:
--   Definitions and structural lemmas for Position Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/PositionOf.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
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
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.ConvolutionTheory Matrix
open scoped ComplexConjugate NumberField.LiesOver
namespace UpperTheory.ConvolutionTheory.L1
section co
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
theorem cpx (w : InfinitePlace K) : IsComplex w := IsTotallyComplex.isComplex w
open Classical in

def co (τ : K →+* ℂ) : mixedSpace K →+* ℂ :=
  if (mk τ).embedding = τ then complexComp ⟨mk τ, cpx _⟩
  else (starRingEnd ℂ).comp (complexComp ⟨mk τ, cpx _⟩)
open Classical in

def cc (w : InfinitePlace K) (τ : K →+* ℂ) : w.Completion →+* ℂ :=
  if w.embedding = τ then Completion.extensionEmbedding w
  else (starRingEnd ℂ).comp (Completion.extensionEmbedding w)
end co
section ext
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F]
variable [IsTotallyComplex E]
end ext
section intersection_update_fsHerm_neg_one
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
def P (τ : K →+* ℂ) (z : ℂ) : InfiniteAdeleRing K := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (along τ z)
def cq (τ : K →+* ℂ) : InfiniteAdeleRing K →+* ℂ :=
  (co τ).comp (InfiniteAdeleRing.ringEquiv_mixedSpace K : InfiniteAdeleRing K →+* mixedSpace K)
end intersection_update_fsHerm_neg_one
section main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F]
  [IsTotallyComplex E] {σ : E ≃ₐ[F] E} {m : ℕ}
end main
end UpperTheory.ConvolutionTheory.L1



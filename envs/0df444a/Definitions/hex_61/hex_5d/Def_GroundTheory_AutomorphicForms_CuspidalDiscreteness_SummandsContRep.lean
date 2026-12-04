-- Prove2me | Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T08:17:27.11176+00:00
-- url     : https://prove2.me/theorems/615dba7c-0d77-5859-9c33-b55484c13d84
-- title:
--   Summands Cont Rep
-- statement:
--   Definitions and structural lemmas for Summands Cont Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
def quotFun (F : normOneGL K n → ℂ) (hF : ∀ γ ∈ Γ₁, ∀ y, F (γ * y) = F y) :
    RightCosetSpace Γ₁ → ℂ :=
  Quotient.lift F fun a b hab => by
    obtain ⟨γ, rfl⟩ := hab
    exact hF γ γ.2 b
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
def IsContRep (φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)) (F : normOneGL K n → ℂ) : Prop :=
  Continuous F ∧ (∀ γ ∈ Γ₁, ∀ y, F (γ * y) = F y) ∧ (fun y => φ (mk Γ₁ y)) =ᵐ[μ] F
variable {μ}
variable (μ)
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]
end CuspidalSpectrum
end
end GroundTheory.Automorphic



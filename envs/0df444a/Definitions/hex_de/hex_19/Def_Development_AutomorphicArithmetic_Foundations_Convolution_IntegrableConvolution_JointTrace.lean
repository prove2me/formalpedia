-- Prove2me | Definitions.hex_de.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointTrace
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointTrace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:43:01.769542+00:00
-- url     : https://prove2.me/theorems/de19dc31-abb1-51b1-82f8-78a00b912997
-- title:
--   Joint Trace
-- statement:
--   Definitions and structural lemmas for Joint Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/JointTrace.lean

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_63.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CutIrr
import Definitions.hex_ce.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_AlgTrace
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1
section Hilbert
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma prj_mem {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (x : H) : prj M x ∈ M := by
  have h : M.topologicalClosure = M := hM.submodule_topologicalClosure_eq
  have h2 : prj M x ∈ M.topologicalClosure := Submodule.starProjection_apply_mem M.topologicalClosure x
  rwa [h] at h2
def cmp (W : Submodule ℂ H) [FiniteDimensional ℂ W] (B : H →L[ℂ] H) : Module.End ℂ W :=
  LinearMap.codRestrict W (((prj W ∘L B : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ W.subtype)
    fun w => prj_mem (Submodule.closed_of_finiteDimensional W) _
end Hilbert
section Slots
variable {Γ G H : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : UnitaryRep Γ H} {V : Submodule ℂ H} {m : ℕ}
  {ι : Fin (m + 1) → G →* Γ} {E : H →L[ℂ] H} {A : Fin (m + 1) → H →L[ℂ] H} {U : H ≃ₗᵢ[ℂ] H}
def eF (B : H →L[ℂ] H) (y : ℝ) : Submodule ℂ H :=
  Module.End.eigenspace (B : H →ₗ[ℂ] H) (y : ℂ)
def Near (V : Submodule ℂ H) (E : H →L[ℂ] H) (A : Fin (m + 1) → H →L[ℂ] H) (y : ℝ)
    (j : Fin (m + 1)) (x : H) : Prop :=
  x ∈ eigIn V E 1 ∧ ∀ k, k ≠ j → x ∈ eF (A k) y
end Slots
end UpperTheory.ConvolutionTheory.L1



-- Prove2me | Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:03:39.385228+00:00
-- url     : https://prove2.me/theorems/5d3f3815-e639-5ae8-928f-03bd67863b96
-- title:
--   Fundamental Domain Riemann Form
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Riemann Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FundamentalDomainRiemannForm.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
noncomputable def stdBasis (g : ℕ) : Module.Basis (Σ _ : Fin g, Fin 2) ℝ (Fin g → ℂ) :=
  Pi.basis fun _ => Complex.basisOneI
noncomputable def imForm {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) :
    (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z w => (z ⬝ᵥ Hm.mulVec (star w)).im)
    (fun z z' w => by simp [add_dotProduct])
    (fun c z w => by simp [smul_dotProduct])
    (fun z w w' => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c z w => by
      have : star (c • w) = c • star w := by ext j; simp
      rw [this, Matrix.mulVec_smul, dotProduct_smul]
      simp)
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol



-- Prove2me | Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
-- name    : GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T07:56:55.790663+00:00
-- url     : https://prove2.me/theorems/0311a824-4891-5bd8-b1f2-d8f6d30e6d41
-- title:
--   Elliptic Local Regularity
-- statement:
--   Definitions and structural lemmas for Elliptic Local Regularity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
def bumpGR (x₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) : ContDiffBump x₀ := ⟨r, R, hr, hrR⟩
def bumpG (x₀ : E) {r R : ℝ} (hr : 0 < r) (hrR : r < R) : 𝓢(E, ℂ) :=
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ (bumpGR x₀ hr hrR : E → ℝ)) :=
    (bumpGR x₀ hr hrR).hasCompactSupport.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (bumpGR x₀ hr hrR : E → ℝ)) :=
    Complex.ofRealCLM.contDiff.comp (bumpGR x₀ hr hrR).contDiff
  h₁.toSchwartzMap h₂
end
end GroundTheory.Automorphic.Sobolev



-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_approx_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:15:29.19693+00:00
-- url     : https://prove2.me/submissions/918ff90c-aa15-4c77-8888-f0607053028b

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Theorems.hex_4d.hex_96.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_rconv_le_uniform
import Theorems.hex_8e.hex_95.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_smooth_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
include μ
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : CompactlySupportedContinuousMap (normOneGL K n) ℂ,
      (∃ B : ℝ, ∀ φ ∈ cuspidalL2 μ, ∀ x, ‖rconv (rationalGLOne K n) μ f' φ x‖ ≤ B * ‖φ‖) ∧
        ∫ x, ‖g x - f' x‖ ∂μ ≤ ε := by
  obtain ⟨U, hU, β, hβ, hβc, hβu, -, hclose⟩ := exists_smooth_approx μ ν g hε
  obtain ⟨B, hB⟩ := exists_norm_rconv_le_uniform μ ν hβ hβc hβu U hU g
  exact ⟨_, ⟨B, hB⟩,
    le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => norm_sub_rev _ _)) hclose⟩
end GroundTheory.Automorphic.CuspidalSpectrum

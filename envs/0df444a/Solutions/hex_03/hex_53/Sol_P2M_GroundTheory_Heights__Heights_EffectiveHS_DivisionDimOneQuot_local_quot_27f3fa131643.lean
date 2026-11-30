-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_local_quot_27f3fa131643
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:55:51.620102+00:00
-- url     : https://prove2.me/submissions/87f7f423-b02f-400f-b6e8-88e397f904e9

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution {f σ : ℂ → ℂ} {z₀ : ℂ} {m : ℕ} (hf : AnalyticAt ℂ f z₀)
    (hσ : AnalyticAt ℂ σ z₀) (hσ0 : σ z₀ = 0) (hσ' : deriv σ z₀ ≠ 0)
    (hfm : ∀ k < m, iteratedDeriv k f z₀ = 0) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q z₀ ∧ (∀ᶠ z in 𝓝 z₀, f z = σ z ^ m * Q z) ∧
      ∀ᶠ z in 𝓝[≠] z₀, σ z ≠ 0 := by
  obtain ⟨u, hu, hu0, hσu⟩ := (hσ.analyticOrderAt_eq_natCast (n := 1)).1
    (by simpa using hσ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hσ0 hσ')
  obtain ⟨f₁, hf₁, hff₁⟩ := (natCast_le_analyticOrderAt (n := m) hf).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2 hfm)
  have hune : ∀ᶠ z in 𝓝 z₀, u z ≠ 0 := hu.continuousAt.eventually_ne hu0
  refine ⟨fun z => f₁ z / u z ^ m, hf₁.div (hu.pow m) (pow_ne_zero _ hu0), ?_, ?_⟩
  · filter_upwards [hσu, hff₁, hune] with z h1 h2 h3
    rw [h2, h1, smul_eq_mul, smul_eq_mul, pow_one, mul_pow]
    field_simp
  · filter_upwards [nhdsWithin_le_nhds hσu, nhdsWithin_le_nhds hune, self_mem_nhdsWithin]
      with z h1 h3 h4
    rw [h1, smul_eq_mul, pow_one]
    exact mul_ne_zero (sub_ne_zero.2 h4) h3
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot

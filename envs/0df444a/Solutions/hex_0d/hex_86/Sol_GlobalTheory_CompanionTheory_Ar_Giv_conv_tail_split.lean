-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.conv_tail_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:49:09.968987+00:00
-- url     : https://prove2.me/submissions/eee0aa20-e1ed-4929-84db-197a599b7ad7

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_07.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsCompactRWSublevel
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_bb.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyRegularizationBoundStatement
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ {X : Type} [MeasurableSpace X] {l : Filter ℝ} (μT : ℝ → Measure X) (μ : Measure X) (gT : ℝ → X → ℝ) (g : X → ℝ) (E : ℝ → Set X) (b : ℝ → ℝ), Tendsto b atTop (𝓝 0) → (∀ R, MeasurableSet (E R)) → AEStronglyMeasurable g μ → (∀ᶠ t in l, AEStronglyMeasurable (gT t) (μT t)) → (∀ᶠ R in atTop, IntegrableOn g (E R) μ ∧ ∫⁻ y in (E R)ᶜ, ‖g y‖ₑ ∂μ ≤ ENNReal.ofReal (b R) ∧ (∀ᶠ t in l, IntegrableOn (gT t) (E R) (μT t) ∧ ∫⁻ y in (E R)ᶜ, ‖gT t y‖ₑ ∂μT t ≤ ENNReal.ofReal (b R)) ∧ Tendsto (fun t => ∫ y in E R, gT t y ∂μT t) l (𝓝 (∫ y in E R, g y ∂μ))) → Integrable g μ ∧ (∀ᶠ t in l, Integrable (gT t) (μT t)) ∧ Tendsto (fun t => ∫ y, gT t y ∂μT t) l (𝓝 (∫ y, g y ∂μ)) := by
  intro X _ l μT μ gT g E b hb hE hg hgT h
  have key : ∀ (ν : Measure X) (f : X → ℝ) (R : ℝ), AEStronglyMeasurable f ν →
      IntegrableOn f (E R) ν → ∫⁻ y in (E R)ᶜ, ‖f y‖ₑ ∂ν ≤ ENNReal.ofReal (b R) →
      Integrable f ν := by
    intro ν f R hm h1 h2
    have h3 : IntegrableOn f (E R)ᶜ ν := ⟨hm.restrict, lt_of_le_of_lt h2 ENNReal.ofReal_lt_top⟩
    have := h1.union h3
    rwa [Set.union_compl_self, integrableOn_univ] at this
  have tb : ∀ (ν : Measure X) (f : X → ℝ) (R : ℝ),
      ∫⁻ y in (E R)ᶜ, ‖f y‖ₑ ∂ν ≤ ENNReal.ofReal (b R) →
      ‖∫ y in (E R)ᶜ, f y ∂ν‖ ≤ max (b R) 0 := by
    intro ν f R h2
    have h5 := (enorm_integral_le_lintegral_enorm (μ := ν.restrict (E R)ᶜ) f).trans h2
    rw [← ofReal_norm_eq_enorm] at h5
    rcases (ENNReal.ofReal_le_ofReal_iff').1 h5 with h6 | h6
    · exact h6.trans (le_max_left _ _)
    · exact h6.trans (le_max_right _ _)
  obtain ⟨R₀, hR₀⟩ := h.exists
  have hgi₀ := key μ g R₀ hg hR₀.1 hR₀.2.1
  refine ⟨hgi₀, ?_, ?_⟩
  · filter_upwards [hR₀.2.2.1, hgT] with t h1 h2
    exact key _ _ R₀ h2 h1.1 h1.2
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    have hbs : ∀ᶠ R in atTop, b R < ε / 3 := hb (Iio_mem_nhds hε3)
    obtain ⟨R, hR, hbR⟩ := (h.and hbs).exists
    have hgi := key μ g R hg hR.1 hR.2.1
    have hlim := Metric.tendsto_nhds.1 hR.2.2.2 (ε / 3) hε3
    filter_upwards [hR.2.2.1, hgT, hlim] with t h1 h2 h3
    have hti := key _ _ R h2 h1.1 h1.2
    rw [← integral_add_compl (hE R) hti, ← integral_add_compl (hE R) hgi]
    have e1 := tb (μT t) (gT t) R h1.2
    have e2 := tb μ g R hR.2.1
    have hm : max (b R) 0 < ε / 3 := max_lt hbR hε3
    rw [Real.dist_eq] at h3 ⊢
    rw [Real.norm_eq_abs] at e1 e2
    obtain ⟨a1, a2⟩ := abs_lt.1 h3
    obtain ⟨b1, b2⟩ := abs_le.1 e1
    obtain ⟨c1, c2⟩ := abs_le.1 e2
    rw [abs_lt]
    constructor <;> linarith
end GlobalTheory.CompanionTheory.Ar.Giv

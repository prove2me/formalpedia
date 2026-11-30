-- Prove2me | solution 1 for RootFieldNumerics.A1.dl_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:47:06.224265+00:00
-- url     : https://prove2.me/submissions/a809dc9d-d169-4868-aa4d-3f40adcbe13d

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_68.hex_9f.Thm_RootFieldNumerics_A1_c2
import Theorems.hex_20.hex_f7.Thm_RootFieldNumerics_A1_levi_base
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.A1
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Filter Topology GlobalTheory.CompanionTheory.Ar.PB
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace RootFieldNumerics.A1
theorem _root_.solution {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P) (j k : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart k).target) (hq : (A.chart k).symm y ∈ (A.chart j).source) (v : Fin e → ℂ) :
    dl A P k y v = dl A P j (A.chart j ((A.chart k).symm y))
      (fderiv ℂ (A.chart j ∘ (A.chart k).symm) y v) := by
  set q := (A.chart k).symm y with hqd
  set c := A.chart j with hc
  have hcqt : c q ∈ c.target := c.map_source hq
  have hsc : c.symm (c q) = q := c.left_inv hq
  set τ := c ∘ (A.chart k).symm with hτd
  have hτ : AnalyticAt ℂ τ y := A.holo k j y ⟨hy, hq⟩
  have hτy : τ y = c q := rfl
  have hgerm : P.φ q ∘ (A.chart k).symm =ᶠ[𝓝 y] (P.φ q ∘ c.symm) ∘ τ := by
    have : ∀ᶠ y' in 𝓝 y, (A.chart k).symm y' ∈ c.source :=
      ((A.chart k).continuousAt_symm hy).preimage_mem_nhds (c.open_source.mem_nhds hq)
    filter_upwards [this] with y' hy'
    simp only [Function.comp_apply, τ, c.left_inv hy']
  have hU : c.symm (c q) ∈ P.U q := by rw [hsc]; exact P.mem_U q
  have h2 := c2 hP q j hcqt hU
  change levi (P.φ q ∘ (A.chart k).symm) y v = _
  rw [levi_congr hgerm, levi_comp v hτ (by rw [hτy]; exact h2), hτy]
  exact levi_base hP q j hcqt hU _
end RootFieldNumerics.A1

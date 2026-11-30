-- Prove2me | solution 1 for RootFieldNumerics.A1.levi_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:10:32.403354+00:00
-- url     : https://prove2.me/submissions/f0845278-6ec5-4c01-8b01-cca49c83e049

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_4d.hex_34.Def_Development_WeilBound_CoreStatements_FlagImmersions_IsPotentialSumPot
import Theorems.hex_68.hex_9f.Thm_RootFieldNumerics_A1_c2
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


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
theorem _root_.solution {A : FinHolAtlas e X} {P : LocPot X} (hP : IsPotential A P) (x : X) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hx : (A.chart j).symm y ∈ P.U x) (w : Fin e → ℂ) :
    levi (P.φ x ∘ (A.chart j).symm) y w = dl A P j y w := by
  set c := A.chart j with hc
  set p := c.symm y with hp
  obtain ⟨W, hWo, hqW, G, hG, hGeq⟩ := hP.2 x p p ⟨hx, P.mem_U p⟩
  have hGa : AnalyticAt ℂ (G ∘ c.symm) y := hG j y ⟨hy, hqW⟩
  have hRe : ContDiffAt ℝ 2 (fun z => ((G ∘ c.symm) z).re) y := by
    have := (Complex.reCLM.contDiff (n := 2)).contDiffAt.comp y
      (hGa.restrictScalars (𝕜 := ℝ)).contDiffAt
    simpa [Function.comp_def] using this
  have hbase : P.φ x ∘ c.symm =ᶠ[𝓝 y]
      fun z => (P.φ p ∘ c.symm) z + 1 * ((G ∘ c.symm) z).re := by
    have hopen : IsOpen (W ∩ P.U x ∩ P.U p) := (hWo.inter (P.isOpen_U x)).inter (P.isOpen_U p)
    have : ∀ᶠ z in 𝓝 y, c.symm z ∈ W ∩ P.U x ∩ P.U p :=
      (c.continuousAt_symm hy).preimage_mem_nhds (hopen.mem_nhds ⟨⟨hqW, hx⟩, P.mem_U p⟩)
    filter_upwards [this] with z hz
    have := hGeq (c.symm z) hz
    simp only [Function.comp_apply, one_mul]
    linarith
  rw [levi_congr hbase, levi_add_smul 1 (c2 hP p j hy (P.mem_U p)) hRe, levi_re_analytic hGa]
  simp only [dl, mul_zero, add_zero]
  rfl
end RootFieldNumerics.A1

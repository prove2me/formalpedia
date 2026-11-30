-- Prove2me | solution 1 for GlobalTheory.rComp_contDiffAt_compatChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:46:49.347271+00:00
-- url     : https://prove2.me/submissions/0f8b1760-ffe4-43b5-a2ea-ae8e111859ea

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_29.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisor
import Theorems.hex_9b.hex_af.Thm_GlobalTheory_isBoundary_sec_ne_zero
import Theorems.hex_23.hex_27.Thm_GlobalTheory_T_potential_smooth_in_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ)
    (D : Fin m → Set X) (hB : IsBoundary A L s D) (i : Fin m)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ)
    (z : Fin e → ℂ) (hz : z ∈ ψ.target) (hzD : ψ.symm z ∉ D i) :
    ContDiffAt ℝ ∞ (rComp L s i ∘ ψ.symm) z := by
  set y0 := ψ.symm z with hy0def
  obtain ⟨hpot, hsec, -, -⟩ := hB i
  have hne : s i y0 y0 ≠ 0 := isBoundary_sec_ne_zero A L s D hB i y0 hzD

  have hΦ : ContDiffAt ℝ ∞ ((L i).φ y0 ∘ ψ.symm) z := GlobalTheory.T.potential_smooth_in_chart A (L i) hpot ψ hψ z hz

  obtain ⟨j, hj⟩ := A.cover y0
  have h2 : AnalyticAt ℂ (A.chart j ∘ ψ.symm) z := (hψ j).2 z ⟨hz, hj⟩
  have h1 : AnalyticAt ℂ (s i y0 ∘ (A.chart j).symm) ((A.chart j ∘ ψ.symm) z) := by
    refine hsec.1 y0 j _ ⟨(A.chart j).map_source hj, ?_⟩
    simp only [Function.comp_apply, Set.mem_preimage, ← hy0def, (A.chart j).left_inv hj]
    exact (L i).mem_U _
  have hev : ∀ᶠ y in 𝓝 z, ψ.symm y ∈ (A.chart j).source :=
    (ψ.continuousAt_symm hz).eventually ((A.chart j).open_source.mem_nhds hj)
  have hS : ContDiffAt ℝ ∞ (s i y0 ∘ ψ.symm) z := by
    refine ((h1.comp h2).contDiffAt (n := ∞)).restrict_scalars ℝ |>.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    simp only [Function.comp_apply, (A.chart j).left_inv hy]
  have hSz : (s i y0 ∘ ψ.symm) z ≠ 0 := hne
  have hG : ContDiffAt ℝ ∞ (fun y => Real.exp 1 -
      Real.log ((‖(s i y0 ∘ ψ.symm) y‖ * Real.exp (-((L i).φ y0 ∘ ψ.symm) y)) ^ 2)) z := by
    refine contDiffAt_const.sub (ContDiffAt.log ?_ ?_)
    · exact ((hS.norm ℝ hSz).mul hΦ.neg.exp).pow 2
    · have : 0 < ‖(s i y0 ∘ ψ.symm) z‖ := norm_pos_iff.mpr hSz
      positivity
  refine hG.congr_of_eventuallyEq ?_
  have hevU : ∀ᶠ y in 𝓝 z, ψ.symm y ∈ (L i).U y0 :=
    (ψ.continuousAt_symm hz).eventually (((L i).isOpen_U y0).mem_nhds ((L i).mem_U y0))
  filter_upwards [hevU] with y hy
  have hg := hsec.2 (ψ.symm y) y0 (ψ.symm y) ⟨(L i).mem_U _, hy⟩
  simp only [Function.comp_apply, rComp, normSec]
  rw [hg]
end GlobalTheory

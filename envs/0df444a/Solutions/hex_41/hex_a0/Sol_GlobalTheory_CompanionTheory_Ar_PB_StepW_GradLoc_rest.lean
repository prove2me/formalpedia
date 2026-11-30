-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:15:10.514124+00:00
-- url     : https://prove2.me/submissions/febc5dc1-17f3-404a-812c-c2192e168c3f

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (i : Fin A.n) (x₀ : X) (W : Set X) (D : X → ℂ) (φ : X → ℝ), IsOpen W → x₀ ∈ W → x₀ ∈ (A.chart i).source → A.HoloOn W D → (∀ y ∈ W, D y ≠ 0) → A.SmoothOn W φ → ∃ c₂ : ℝ, 0 ≤ c₂ ∧ ∀ᶠ u in nhds (A.chart i x₀), DifferentiableAt ℝ (fun y => Real.log ‖D ((A.chart i).symm y)‖ - φ ((A.chart i).symm y)) u ∧ ‖fderiv ℝ (fun y => Real.log ‖D ((A.chart i).symm y)‖ - φ ((A.chart i).symm y)) u‖ ≤ c₂ := by
  intro e X _ A i x₀ W D φ hW hx₀ hi hD hDne hφ
  set ψ := A.chart i with hψ
  have hu₀ : ψ x₀ ∈ ψ.target := ψ.map_source hi
  have hsx : ψ.symm (ψ x₀) = x₀ := ψ.left_inv hi
  have hmem : ψ x₀ ∈ ψ.target ∩ ψ.symm ⁻¹' W := ⟨hu₀, by show ψ.symm (ψ x₀) ∈ W; rw [hsx]; exact hx₀⟩
  have hDa : AnalyticAt ℂ (fun y => D (ψ.symm y)) (ψ x₀) := hD i _ hmem
  have hDc : ContDiffAt ℝ 2 (fun y => D (ψ.symm y)) (ψ x₀) := (hDa.contDiffAt (n := 2)).restrict_scalars ℝ
  have hne : D (ψ.symm (ψ x₀)) ≠ 0 := by rw [hsx]; exact hDne _ hx₀
  have hlog : ContDiffAt ℝ 2 (fun y => Real.log ‖D (ψ.symm y)‖) (ψ x₀) :=
    (hDc.norm ℝ hne).log (norm_ne_zero_iff.2 hne)
  have hφc : ContDiffAt ℝ 2 (fun y => φ (ψ.symm y)) (ψ x₀) :=
    (((hφ i).contDiffAt ((ψ.isOpen_inter_preimage_symm hW).mem_nhds hmem))).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hf := hlog.sub hφc
  have hfc : ContinuousAt (fderiv ℝ (fun y => Real.log ‖D (ψ.symm y)‖ - φ (ψ.symm y))) (ψ x₀) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuousAt
  refine ⟨‖fderiv ℝ (fun y => Real.log ‖D (ψ.symm y)‖ - φ (ψ.symm y)) (ψ x₀)‖ + 1, by positivity, ?_⟩
  have e1 := hf.eventually (by simp)
  have e2 := hfc.norm.eventually_lt (continuousAt_const (y := ‖fderiv ℝ (fun y => Real.log ‖D (ψ.symm y)‖ - φ (ψ.symm y)) (ψ x₀)‖ + 1)) (by linarith)
  filter_upwards [e1, e2] with u h1 h2
  exact ⟨h1.differentiableAt (by simp), h2.le⟩
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc

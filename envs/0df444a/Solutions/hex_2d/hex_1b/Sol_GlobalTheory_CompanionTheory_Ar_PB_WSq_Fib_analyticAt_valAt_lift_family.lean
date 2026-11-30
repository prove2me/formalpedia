-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.analyticAt_valAt_lift_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:13:30.634158+00:00
-- url     : https://prove2.me/submissions/10927a24-ab25-4c21-807a-6ab3c1db209a

import Mathlib
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_0a.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtHolomorphicComposition
import Definitions.hex_70.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ValueConstantOnOrbit
import Definitions.hex_c0.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFunctionAnalyticOnChart
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_ValHolo_holoOn_valAt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_e7.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Fib_valAt_eq_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (x : (Σ k, ι k) → Ω) (s : Ω) (e n : ℕ) (Rb : AnLogRes (mCoordIdeal x) ⊤ n) (Un : Set (Fin e → ℂ)) (bp : (Fin e → ℂ) → Rb.X) (w₀ : Fin e → ℂ), IsOpen Un → w₀ ∈ Un → ContinuousOn bp Un → (∀ k, AnalyticOnNhd ℂ (Rb.A.chart k ∘ bp) (Un ∩ bp ⁻¹' (Rb.A.chart k).source)) → RegAt x (mCoordIdeal (Rb.lift (bp w₀) (bp w₀))) s → AnalyticAt ℂ (fun w => valAt x s (Rb.lift (bp w) (bp w))) w₀ := by
  intro K _ ι _ Ω _ x s e n Rb Un bp w₀ hUn hw₀ hbp hchart hreg
  obtain ⟨W', hW'o, hx₀W', hW'U, hW'holo⟩ :=
    GlobalTheory.CompanionTheory.Ar.PB.StepW.ValHolo.holoOn_valAt K ι Ω x s n Rb.X Rb.A (Rb.U (bp w₀))
      (Rb.lift (bp w₀)) (bp w₀) (Rb.isOpen_U _) (Rb.mem_U _) (fun q => Rb.holo _ q)
      (fun y hy => Rb.mem _ y hy) hreg
  obtain ⟨j, hj⟩ := Rb.A.cover (bp w₀)
  have hg : AnalyticAt ℂ ((fun y => GroundTheory.Heights₂.Heights.LowerBoundFree.valAt x s (Rb.lift (bp w₀) y)) ∘ (Rb.A.chart j).symm) ((Rb.A.chart j) (bp w₀)) := by
    apply hW'holo j
    refine ⟨(Rb.A.chart j).map_source hj, ?_⟩
    show (Rb.A.chart j).symm ((Rb.A.chart j) (bp w₀)) ∈ W'
    rw [(Rb.A.chart j).left_inv hj]
    exact hx₀W'
  have hf : AnalyticAt ℂ ((Rb.A.chart j) ∘ bp) w₀ := hchart j w₀ ⟨hw₀, hj⟩
  have hcomp : AnalyticAt ℂ (((fun y => GroundTheory.Heights₂.Heights.LowerBoundFree.valAt x s (Rb.lift (bp w₀) y)) ∘ (Rb.A.chart j).symm) ∘ ((Rb.A.chart j) ∘ bp)) w₀ :=
    AnalyticAt.comp_of_eq (g := (fun y => GroundTheory.Heights₂.Heights.LowerBoundFree.valAt x s (Rb.lift (bp w₀) y)) ∘ (Rb.A.chart j).symm) (f := (Rb.A.chart j) ∘ bp) hg hf rfl
  refine hcomp.congr ?_
  have hcont : ContinuousAt bp w₀ := hbp.continuousAt (hUn.mem_nhds hw₀)
  have hnhds : bp ⁻¹' ((Rb.A.chart j).source ∩ W') ∈ 𝓝 w₀ :=
    hcont.preimage_mem_nhds (((Rb.A.chart j).open_source.inter hW'o).mem_nhds ⟨hj, hx₀W'⟩)
  filter_upwards [hnhds] with w hw
  obtain ⟨hws, hwW⟩ := hw
  show GroundTheory.Heights₂.Heights.LowerBoundFree.valAt x s (Rb.lift (bp w₀) ((Rb.A.chart j).symm ((Rb.A.chart j) (bp w)))) = GroundTheory.Heights₂.Heights.LowerBoundFree.valAt x s (Rb.lift (bp w) (bp w))
  rw [(Rb.A.chart j).left_inv hws]
  exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib.valAt_eq_of_sameOrbit K ι Ω x s _ _ (Rb.mem _ _ (Rb.mem_U _))
    (Rb.compat (bp w) (bp w₀) (bp w) ⟨Rb.mem_U _, hW'U hwW⟩)).symm
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Fib

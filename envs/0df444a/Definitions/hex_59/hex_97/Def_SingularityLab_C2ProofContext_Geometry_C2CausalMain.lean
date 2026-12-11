-- Prove2me | Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
-- name    : SingularityLab_C2ProofContext_Geometry_C2CausalMain
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:35:25.225131+00:00
-- url     : https://prove2.me/theorems/59976467-a4e9-5c22-a1d3-5c6b1e6e48a1
-- title:
--   Singularity Theorems II: C2CausalMain construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2CausalMain`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.radial_basic`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_ccPiece`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_ends`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_gA`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_piece_aux`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_properTime`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero_log`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CausalMain.lean, retained whole commands within lines 103–232. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CausalMain.lean#L103-L232. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.PWC2
end SingularityLab.Geometry.PWC2
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.SG24Spec
end SingularityLab.Geometry.SG24Spec
namespace SingularityLab.Geometry.SG26Spec
end SingularityLab.Geometry.SG26Spec
namespace SingularityLab.Geometry.SG27Cone
end SingularityLab.Geometry.SG27Cone
namespace SingularityLab.Geometry.SG27Spec
end SingularityLab.Geometry.SG27Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.ChartPiece
end SingularityLab.Geometry.LorentzSpacetime.ChartPiece
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetime.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.CCPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureCausalC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
end SingularityLab.Geometry.LorentzSpacetimeC2.IsPWFutureTimelikeC2
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
end SingularityLab.Geometry.LorentzSpacetimeC2.TLPiece
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneC
end SingularityLab.Geometry.LorentzSpacetimeC2.coneC
namespace SingularityLab.Geometry.LorentzSpacetimeC2.coneT
end SingularityLab.Geometry.LorentzSpacetimeC2.coneT
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}









theorem radial_basic (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    S.radialC e Φ x y s ∈ e.source ∧ ContinuousAt (S.radialC e Φ x y) s ∧
      ContDiffAt ℝ 1 (fun r => e (S.radialC e Φ x y r)) s ∧
      e (S.radialC e Φ x y s) = S.expRead e (e x) (s • logVec e Φ x y) ∧
      s ∈ S.domC e 0 (e x, logVec e Φ x y) := by
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hw : logVec e Φ x y ∈ Metric.ball (0 : E) ρ := log_mem hL hx.2 hy.2
  have hJ : s ∈ Ioo (-κ) (1 + κ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hdom := (hD.2.1 (e x) hxρ _ hw).1 s hJ
  have hcont : ContinuousOn (fun r : ℝ => S.expCurve e (e x) (logVec e Φ x y) r)
      (Ioo (-κ) (1 + κ)) := by
    have := hD.2.2.2.1.comp (continuousOn_id.prodMk (continuousOn_const
      (c := (e x, logVec e Φ x y)))) (fun r hr => ⟨hr, hxρ, hw⟩)
    simpa [Function.comp_def] using this
  have hc : ContDiffOn ℝ 1 (fun r : ℝ => (e (S.expCurve e (e x) (logVec e Φ x y) r),
      deriv (fun τ => e (S.expCurve e (e x) (logVec e Φ x y) τ)) r)) (Ioo (-κ) (1 + κ)) := by
    have := hD.2.2.1.comp (contDiffOn_id.prodMk (contDiffOn_const
      (c := (e x, logVec e Φ x y)))) (fun r hr => ⟨hr, hxρ, hw⟩)
    simpa [Function.comp_def] using this
  exact ⟨hdom.2, hcont.continuousAt (isOpen_Ioo.mem_nhds hJ),
    hc.fst.contDiffAt (isOpen_Ioo.mem_nhds hJ), (radial_read hR hxρ hw hs).2, hdom.1⟩

/-- The actual metric velocity norm of the radial curve is `Q_x(y)` on `[0,1]`. -/
theorem radial_gA (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    S.gA (S.radialC e Φ x y) (vel (S.radialC e Φ x y)) (vel (S.radialC e Φ x y)) s =
      S.logQ e he Φ x y := by
  obtain ⟨hsrc, hcont, hcd, -, -⟩ := radial_basic hD hκ hL hR hx hy hs
  rw [S.gA_vel_chart (curveDiffAt_of_c1 he hsrc hcont hcd) he hsrc]
  exact radial_norm hD hL hR hG (ball_r_sub hL hx.2) (log_mem hL hx.2 hy.2) hs

theorem radial_properTime (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) :
    S.properTimeC2 (S.radialC e Φ x y) 0 1 = S.logRho e he Φ x y := by
  unfold properTimeC2
  rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (-(S.logQ e he Φ x y)))
    (fun s hs => ?_)]
  · simp [logRho]
  · rw [uIcc_of_le zero_le_one] at hs
    simp only
    rw [radial_gA hD hκ hL hR hG hx hy hs]

theorem radial_ends (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r) :
    S.radialC e Φ x y 0 = x ∧ S.radialC e Φ x y 1 = y := by
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hw : logVec e Φ x y ∈ Metric.ball (0 : E) ρ := log_mem hL hx.2 hy.2
  refine ⟨?_, ?_⟩
  · show S.expCurve e (e x) (logVec e Φ x y) 0 = x
    rw [(hD.2.1 (e x) hxρ _ hw).2.2.1, e.left_inv hx.1]
  · show S.expPoint e (e x) (Φ (e x) (e y)) = y
    rw [(hL.2.2.2.1 (e x) hx.2 (e y) hy.2).2.2, e.left_inv hy.1]

theorem radial_piece_aux (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hc : S.coneC e he (e x) (logVec e Φ x y)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (S.radialC e Φ x y) s ∧
      ContDiffAt ℝ 1 (fun r => chartAt E (S.radialC e Φ x y s) (S.radialC e Φ x y r)) s ∧
      vel (E := E) (S.radialC e Φ x y) s ≠ 0 ∧
      S.IsFutureVecC2 (S.radialC e Φ x y s) (vel (S.radialC e Φ x y) s) := by
  obtain ⟨hsrc, hcont, hcd, -, -⟩ := radial_basic hD hκ hL hR hx hy hs
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hw : logVec e Φ x y ∈ Metric.ball (0 : E) ρ := log_mem hL hx.2 hy.2
  have hdiff := curveDiffAt_of_c1 he hsrc hcont hcd
  have hder := deriv_chart hdiff he hsrc
  have hcone := radial_cone_all hD hκ hL hR hG hxρ hw hc s hs
  have hv0 : vel (E := E) (S.radialC e Φ x y) s ≠ 0 := by
    intro h0
    apply hcone.1
    show deriv (fun r => e (S.radialC e Φ x y r)) s = 0
    rw [hder]; simp [rep, h0]
  refine ⟨hcont, contDiffAt_pref_of_chart hcont he hsrc hcd, hv0, ?_⟩
  have hgA : S.gA (S.radialC e Φ x y) (vel (S.radialC e Φ x y))
      (vel (S.radialC e Φ x y)) s ≤ 0 := by
    rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hc.2.1
  refine (S.isFutureVecC2_iff_chart hgA hv0 he hsrc).2 ?_
  have ht := coneC_time_neg (radial_target hD hκ hxρ hw hs) hcone
  have : deriv (fun r => e (S.radialC e Φ x y r)) s = rep e (S.radialC e Φ x y)
      (vel (S.radialC e Φ x y)) s := hder
  change (S.metric e he).g (e (S.radialC e Φ x y s))
    (S.timeField e he (e (S.radialC e Φ x y s)))
    (deriv (fun r => e (S.radialC e Φ x y r)) s) < 0 at ht
  rw [this] at ht
  exact ht

theorem radial_ccPiece (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hc : S.coneC e he (e x) (logVec e Φ x y)) : S.CCPiece (S.radialC e Φ x y) 0 1 := by
  refine ⟨zero_lt_one, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := radial_piece_aux hD hκ hL hR hG hx hy hc hs
  refine ⟨h1, h2, h3, ?_, h4⟩
  rw [radial_gA hD hκ hL hR hG hx hy hs]; exact hc.2.1



theorem radial_zero_log (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) {x y : X}
    (hx : x ∈ chartBallSet e x₀ r) (hy : y ∈ chartBallSet e x₀ r)
    (hw0 : logVec e Φ x y = 0) :
    x = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, S.radialC e Φ x y s = x := by
  have hxρ : e x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx.2
  have hexy : e x = e y := by
    have := log_exp hL hx.2 hy.2
    rw [show Φ (e x) (e y) = 0 from hw0, expRead_zero hZ hxρ] at this
    exact this
  refine ⟨e.injOn hx.1 hy.1 hexy, fun s hs => ?_⟩
  obtain ⟨hsrc, -, -, hread, -⟩ := radial_basic hD hκ hL hR hx hy hs
  rw [hw0, smul_zero, expRead_zero hZ hxρ] at hread
  exact e.injOn hsrc hx.1 hread



















end LorentzSpacetimeC2

end SingularityLab.Geometry



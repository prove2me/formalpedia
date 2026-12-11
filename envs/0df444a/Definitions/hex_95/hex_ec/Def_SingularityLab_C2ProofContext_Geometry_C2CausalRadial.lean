-- Prove2me | Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
-- name    : SingularityLab_C2ProofContext_Geometry_C2CausalRadial
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:33:03.020721+00:00
-- url     : https://prove2.me/theorems/95ec3fb1-1a43-5912-8a1a-e0bef111b140
-- title:
--   Singularity Theorems II: C2CausalRadial construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2CausalRadial`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.ball_r_sub`, `SingularityLab.Geometry.LorentzSpacetimeC2.fderiv_expRead_injective`, `SingularityLab.Geometry.LorentzSpacetimeC2.gauss_of`, `SingularityLab.Geometry.LorentzSpacetimeC2.hasFDerivAt_expRead`, `SingularityLab.Geometry.LorentzSpacetimeC2.log_exp`, `SingularityLab.Geometry.LorentzSpacetimeC2.log_mem`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_cone_all`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_continuous`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_hasDerivAt`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_ne_zero`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_norm`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_read`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_target`, `SingularityLab.Geometry.LorentzSpacetimeC2.radial_zero`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2CausalRadial.lean, retained whole commands within lines 35–222. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2CausalRadial.lean#L35-L222. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone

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
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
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

open ContinuousLinearMap Filter Topology Set SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

theorem log_exp (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : S.expRead e x (Φ x y) = y :=
  (hL.2.2.2.1 x hx y hy).2.1

theorem log_mem (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : Φ x y ∈ Metric.ball (0 : E) ρ :=
  (hL.2.2.2.1 x hx y hy).1



theorem ball_r_sub (hL : ExpLogProps S e x₀ ρ r Φ) : Metric.ball x₀ r ⊆ Metric.ball x₀ ρ :=
  Metric.ball_subset_ball hL.2.1

theorem hasFDerivAt_expRead (hL : ExpLogProps S e x₀ ρ r Φ) {x v : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hv : v ∈ Metric.ball (0 : E) ρ) :
    HasFDerivAt (S.expRead e x) (fderiv ℝ (S.expRead e x) v) v :=
  ((hL.2.2.1 x hx).2 v hv).1

theorem fderiv_expRead_injective (hL : ExpLogProps S e x₀ ρ r Φ) {x v : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hv : v ∈ Metric.ball (0 : E) ρ) :
    Function.Injective (fderiv ℝ (S.expRead e x) v) := by
  obtain ⟨L, hL'⟩ := ((hL.2.2.1 x hx).2 v hv).2
  rw [← hL']; exact L.injective





/-- The Gauss identity of the same actual `Exp`. -/
theorem gauss_of (hG : ExpGaussProps S e he x₀ ρ κ) {x v : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hv : v ∈ Metric.ball (0 : E) ρ) (u : E) :
    (S.metric e he).g (S.expRead e x v) (fderiv ℝ (S.expRead e x) v u)
      (fderiv ℝ (S.expRead e x) v v) = (S.metric e he).g x u v :=
  (hG x hx v hv u).2.2.2.2.2.2.2







/-- The actual `e`-velocity of the radial geodesic at `s ∈ (0,1]`. -/
theorem radial_hasDerivAt (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    {x w : E} (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun r => e (S.expCurve e x w r)) (fderiv ℝ (S.expRead e x) (s • w) w) s := by
  obtain ⟨hIcc, -, -, h1⟩ := hR x hx w hw
  rcases eq_or_lt_of_le hs.2 with h | h
  · subst h; simpa using h1
  have hsw : s • w ∈ Metric.ball (0 : E) ρ := (hIcc s ⟨hs.1.le, h.le⟩).1
  have hf : HasDerivAt (fun r : ℝ => S.expRead e x (r • w)) (fderiv ℝ (S.expRead e x) (s • w) w) s := by
    have := (hasFDerivAt_expRead hL hx hsw).comp_hasDerivAt s ((hasDerivAt_id s).smul_const w)
    simpa [Function.comp_def] using this
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 h] with r hr
  exact (hIcc r ⟨hr.1.le, hr.2.le⟩).2.2

/-- The actual `e`-reading and velocity of the radial geodesic at `0`. -/
theorem radial_zero (hD : ExpDomainProps S e x₀ ρ κ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) :
    e (S.expCurve e x w 0) = x ∧ deriv (fun r => e (S.expCurve e x w r)) 0 = w :=
  ⟨(hD.2.1 x hx w hw).2.2.2.1, (hD.2.1 x hx w hw).2.2.2.2.1⟩

theorem radial_read (hR : ExpRadialProps S e x₀ ρ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s • w ∈ Metric.ball (0 : E) ρ ∧ e (S.expCurve e x w s) = S.expRead e x (s • w) :=
  ⟨(hR x hx w hw).1 s hs |>.1, (hR x hx w hw).1 s hs |>.2.2⟩

/-- **Norm conservation** along the same actual radial geodesic on `[0,1]` (Gauss). -/
theorem radial_norm (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ) {x w : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (S.metric e he).g (e (S.expCurve e x w s)) (deriv (fun r => e (S.expCurve e x w r)) s)
      (deriv (fun r => e (S.expCurve e x w r)) s) = (S.metric e he).g x w w := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; rw [(radial_zero hD hx hw).1, (radial_zero hD hx hw).2]
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨h, hs.2⟩
  rw [(radial_hasDerivAt hL hR hx hw hs').deriv, (radial_read hR hx hw hs).2]
  have hsw := (radial_read hR hx hw hs).1
  have hg := gauss_of hG hx hsw w
  simp only [map_smul, smul_eq_mul] at hg
  exact mul_left_cancel₀ h.ne' hg

theorem radial_ne_zero (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) (hw0 : w ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (fun r => e (S.expCurve e x w r)) s ≠ 0 := by
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; rw [(radial_zero hD hx hw).2]; exact hw0
  rw [(radial_hasDerivAt hL hR hx hw ⟨h, hs.2⟩).deriv]
  intro h0
  exact hw0 (fderiv_expRead_injective hL hx (radial_read hR hx hw hs).1
    (h0.trans (map_zero _).symm))

/-- Continuity of the actual radial reading and velocity on `[0,1]`. -/
theorem radial_continuous (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ) {x w : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (fun r => e (S.expCurve e x w r)) s ∧
      ContinuousAt (deriv (fun r => e (S.expCurve e x w r))) s := by
  have hJ : s ∈ Ioo (-κ) (1 + κ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContDiffOn ℝ 1 (fun r : ℝ => (e (S.expCurve e x w r),
      deriv (fun τ => e (S.expCurve e x w τ)) r)) (Ioo (-κ) (1 + κ)) := by
    have := hD.2.2.1.comp (contDiffOn_id.prodMk (contDiffOn_const (c := (x, w))))
      (fun r hr => ⟨hr, hx, hw⟩)
    simpa [Function.comp_def] using this
  have hca := (hc.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hJ))
  exact ⟨hca.fst, hca.snd⟩

theorem radial_target (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ) {x w : E}
    (hx : x ∈ Metric.ball x₀ ρ) (hw : w ∈ Metric.ball (0 : E) ρ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : e (S.expCurve e x w s) ∈ e.target :=
  e.map_source ((hD.2.1 x hx w hw).1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2

/-- **Future orientation along the radial geodesic**: a nonzero future causal initial velocity
stays nonzero future causal on `[0,1]`. -/
theorem radial_cone_all (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x w : E} (hx : x ∈ Metric.ball x₀ ρ)
    (hw : w ∈ Metric.ball (0 : E) ρ) (hc : S.coneC e he x w) :
    ∀ s ∈ Icc (0 : ℝ) 1, S.coneC e he (e (S.expCurve e x w s))
      (deriv (fun r => e (S.expCurve e x w r)) s) := by
  set c : ℝ → E := fun r => e (S.expCurve e x w r) with hc_def
  set φ : ℝ → ℝ := fun s => (S.metric e he).g (c s) (S.timeField e he (c s)) (deriv c s)
  have hxt : x ∈ e.target := hD.1 hx
  have hφc : ContinuousOn φ (Icc 0 1) := fun s hs => by
    obtain ⟨h1, h2⟩ := radial_continuous hD hκ hx hw hs
    have hcU : c s ∈ (S.metric e he).U := by rw [S.domain]; exact radial_target hD hκ hx hw hs
    have hg : ContinuousAt (fun s => (S.metric e he).g (c s)) s :=
      ContinuousAt.comp (g := (S.metric e he).g) (f := c)
        (((S.metric e he).c2.continuousOn.continuousAt
          ((S.metric e he).isOpen_U.mem_nhds hcU))) h1
    have hT : ContinuousAt (fun s => S.timeField e he (c s)) s :=
      ContinuousAt.comp (g := S.timeField e he) (f := c)
        ((S.timeField_cont e he).continuousAt
          (e.open_target.mem_nhds (radial_target hD hκ hx hw hs))) h1
    exact ((hg.clm_apply hT).clm_apply h2).continuousWithinAt
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, (S.metric e he).g (c s) (deriv c s) (deriv c s) ≤ 0 :=
    fun s hs => by rw [radial_norm hD hL hR hG hx hw hs]; exact hc.2.1
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, deriv c s ≠ 0 := fun s hs =>
    radial_ne_zero hD hL hR hx hw hc.1 hs
  have hφne : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≠ 0 := fun s hs =>
    SG27Cone.T_ne_of_causal (isLorentzian_target (radial_target hD hκ hx hw hs))
      (timeField_neg_target (radial_target hD hκ hx hw hs)) (hnorm s hs) (hne s hs)
  have hφ0 : φ 0 < 0 := by
    simp only [φ, hc_def, (radial_zero hD hx hw).1, (radial_zero hD hx hw).2]
    exact coneC_time_neg hxt hc
  intro s hs
  refine ⟨hne s hs, hnorm s hs, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨s', hs', hφs'⟩ := intermediate_value_Icc hs.1 (hφc.mono (Icc_subset_Icc le_rfl hs.2))
    ⟨hφ0.le, hcon.le⟩
  exact hφne s' ⟨hs'.1, hs'.2.trans hs.2⟩ hφs'



end LorentzSpacetimeC2

end SingularityLab.Geometry



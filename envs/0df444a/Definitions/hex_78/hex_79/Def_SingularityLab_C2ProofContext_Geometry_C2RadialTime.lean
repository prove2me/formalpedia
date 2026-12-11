-- Prove2me | Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
-- name    : SingularityLab_C2ProofContext_Geometry_C2RadialTime
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:31:38.474686+00:00
-- url     : https://prove2.me/theorems/78797658-ee49-5165-90a9-3f64f0263d02
-- title:
--   Singularity Theorems II: C2RadialTime construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.C2RadialTime`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzSpacetimeC2.isFutureVecC2_iff_chart`, `SingularityLab.Geometry.cone_same_C2`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2RadialTime.lean, retained whole commands within lines 27–89. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2RadialTime.lean#L27-L89. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily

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
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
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

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Lorentz algebra: two timelike vectors in the same cone test a causal nonzero
vector identically. -/
theorem cone_same_C2 {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {u w v : E} (hu : b u u < 0)
    (hw : b w w < 0) (huw : b u w < 0) (hv : b v v ≤ 0) (hv0 : v ≠ 0) (huv : b u v < 0) :
    b w v < 0 := by
  by_contra hcon
  push Not at hcon
  set f : ℝ → ℝ := fun l => (1 - l) * b u v + l * b w v
  have hfc : ContinuousOn f (Icc 0 1) := by fun_prop
  have h0 : f 0 ≤ 0 := by simp [f]; linarith
  have h1 : 0 ≤ f 1 := by simp [f]; linarith
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc (zero_le_one) hfc ⟨h0, h1⟩
  set ul : E := (1 - l) • u + l • w
  have hul : b ul ul < 0 := by
    rw [symm_form_comb hb.symm]
    rcases eq_or_lt_of_le hl.1 with h | h
    · subst h; simp; exact hu
    · have : 0 < l ^ 2 := by positivity
      nlinarith [sq_nonneg (1 - l), mul_nonneg (sub_nonneg.2 hl.2) hl.1]
  have hperp : b ul v = 0 := by
    simp only [ul, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    simpa [f] using hfl
  have := hb.pos_of_perp_timelike hul hperp hv0
  linarith

variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- **Chart dictionary for future direction** (same `C²` metric and time field). -/
theorem isFutureVecC2_iff_chart {x : X} {v : E} (hv : (S.met x).g (chartAt E x x) v v ≤ 0)
    (hv0 : v ≠ 0) {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (hx : x ∈ e.source) :
    S.IsFutureVecC2 x v ↔
      (S.metric e he).g (e x) (S.timeField e he (e x)) (trD (chartAt E x) e x v) < 0 := by
  set c := chartAt E x with hc_def
  have hc : c ∈ atlas E X := chart_mem_atlas E x
  have hxc : x ∈ c.source := mem_chart_source E x
  set b := (S.metric e he).g (e x) with hb_def
  have hb : IsLorentzian b := (S.metric e he).lorentz _ (S.metric_mem_U he hx)
  set D := trD c e x with hD_def
  have hcomp := S.timeField_compat c hc e he (c x) (mem_transition_source hxc hx)
  rw [transition_apply_chart hxc] at hcomp
  have hTc : (S.metric c hc).g (c x) (S.timeField c hc (c x)) (S.timeField c hc (c x)) < 0 :=
    S.timeField_timelike c hc (c x) (c.map_source hxc)
  have hTe : b (S.timeField e he (e x)) (S.timeField e he (e x)) < 0 :=
    S.timeField_timelike e he (e x) (e.map_source hx)
  have hu : b (D (S.timeField c hc (c x))) (D (S.timeField c hc (c x))) < 0 := by
    rw [← S.g_trD hc he hxc hx]; exact hTc
  have hv' : b (D v) (D v) ≤ 0 := by rw [← S.g_trD hc he hxc hx]; exact hv
  have hv0' : D v ≠ 0 := fun h => hv0 (trD_injective hc he hxc hx (h.trans (map_zero D).symm))
  have huw : b (D (S.timeField c hc (c x))) (S.timeField e he (e x)) < 0 := by
    rw [hb.symm]; exact hcomp
  have hfut : S.IsFutureVecC2 x v ↔ b (D (S.timeField c hc (c x))) (D v) < 0 := by
    simp only [IsFutureVecC2, timeVecC2, met]
    rw [S.g_trD hc he hxc hx]
  rw [hfut]
  constructor
  · exact fun h => cone_same_C2 hb hu hTe huw hv' hv0' h
  · exact fun h => cone_same_C2 hb hTe hu (by rw [hb.symm]; exact huw) hv' hv0' h

variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



variable (S)





end LorentzSpacetimeC2

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



end LorentzSpacetimeC2



end SingularityLab.Geometry



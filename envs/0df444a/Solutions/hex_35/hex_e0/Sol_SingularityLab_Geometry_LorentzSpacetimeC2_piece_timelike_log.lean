-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.piece_timelike_log
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:16:57.655059+00:00
-- url     : https://prove2.me/submissions/4240dbf6-8eca-4468-9c14-b170b36e98ab

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_37.hex_fb.Def_SingularityLab_C2ProofContext_Geometry_C2CausalCone
import Definitions.hex_24.hex_62.Def_SingularityLab_C2ProofContext_Geometry_C2CausalDefs
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_9d.hex_23.Def_SingularityLab_C2ProofContext_Geometry_C2ExpDefs
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_78.hex_79.Def_SingularityLab_C2ProofContext_Geometry_C2RadialTime
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_b0.hex_12.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialVelocityProps
import Theorems.hex_1d.hex_4d.Thm_SingularityLab_Geometry_SG27Cone_reverse_cs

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

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace SG27Cone

variable {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsLorentzian b) {T : E} (hT : b T T < 0)
include hb hT



private theorem inner_neg_of_timelike {u v : E} (hu : b u u < 0) (hTu : b T u < 0) (hv : b v v ≤ 0)
    (hv0 : v ≠ 0) (hTv : b T v < 0) : b u v < 0 :=
  cone_same_C2 hb hT hu hTu hv hv0 hTv







end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}









private theorem coneT.coneC {y u : E} (h : S.coneT e he y u) : S.coneC e he y u :=
  ⟨by rintro rfl; simp [coneT] at h, h.1.le, h.2.le⟩



private theorem coneC_of_c0 {y u : E} (h : S.coneC0 e he y u) (hu : u ≠ 0) : S.coneC e he y u :=
  ⟨hu, h⟩



private theorem coneT_smul {y u : E} {l : ℝ} (hl : 0 < l) (h : S.coneT e he y u) :
    S.coneT e he y (l • u) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.1, mul_pos hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_neg_of_pos_of_neg hl h.2







private theorem isOpen_coneT (y : E) : IsOpen {u : E | S.coneT e he y u} := by
  have h1 : Continuous fun u : E => (S.metric e he).g y u u := by fun_prop
  have h2 : Continuous fun u : E => (S.metric e he).g y (S.timeField e he y) u := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)



/-- A future timelike and a nonzero future causal vector: `g(u,v) < 0`. -/
private theorem coneT_inner_neg {y u v : E} (hy : y ∈ e.target) (hu : S.coneT e he y u)
    (hv : S.coneC e he y v) : (S.metric e he).g y u v < 0 :=
  SG27Cone.inner_neg_of_timelike (isLorentzian_target hy) (timeField_neg_target hy)
    hu.1 hu.2 hv.2.1 hv.1 (coneC_time_neg hy hv)



end LorentzSpacetimeC2







end SingularityLab.Geometry

end

section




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













private theorem contDiffAt_log (hL : ExpLogProps S e x₀ ρ r Φ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) : ContDiffAt ℝ 1 (fun q : E × E => Φ q.1 q.2) (x, y) :=
  hL.2.2.2.2.1.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hx, hy⟩)

/-- `η′ = D_v expRead(x, w) w′` for `w(t) = Φ(x, η t)`. -/
private theorem hasDerivAt_log (hL : ExpLogProps S e x₀ ρ r Φ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) :
    ∃ w' : E, HasDerivAt (fun s => Φ x (η s)) w' t ∧
      deriv η t = fderiv ℝ (S.expRead e x) (Φ x (η t)) w' := by
  have hΦ := (contDiffAt_log hL hx hηt).differentiableAt (by norm_num)
  have hw := hΦ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk hd.hasDerivAt)
  refine ⟨_, hw, ?_⟩
  have hc := (hasFDerivAt_expRead hL (ball_r_sub hL hx) (log_mem hL hx hηt)).comp_hasDerivAt t hw
  have hev : (fun s => S.expRead e x (Φ x (η s))) =ᶠ[𝓝 t] η := by
    filter_upwards [hd.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hηt)] with s hs
    exact log_exp hL hx hs
  exact (hc.congr_of_eventuallyEq hev.symm).deriv



/-- **`Q′ = 2 g(η′, P)`** (same `C¹` log and Gauss). -/
private theorem hasDerivAt_logQ (hD : ExpDomainProps S e x₀ ρ κ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {t : ℝ} (hηt : η t ∈ Metric.ball x₀ r) (hd : DifferentiableAt ℝ η t) :
    HasDerivAt (fun s => (S.metric e he).g x (Φ x (η s)) (Φ x (η s)))
      (2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t := by
  obtain ⟨w', hw, hdη⟩ := hasDerivAt_log hL hx hηt hd
  have hQ := ((hasDerivAt_const t ((S.metric e he).g x)).clm_apply hw).clm_apply hw
  simp only [zero_apply, zero_add] at hQ
  have hxt : x ∈ e.target := hD.1 (ball_r_sub hL hx)
  have hg := gauss_of hG (ball_r_sub hL hx) (log_mem hL hx hηt) w'
  rw [log_exp hL hx hηt, ← hdη] at hg
  rw [hg]
  exact hQ.congr_deriv (by rw [(isLorentzian_target (S := S) (he := he) hxt).symm w' (Φ x (η t))]; ring)























end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem continuousAt_deriv_of_c1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {x : ℝ} (h : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  obtain ⟨u, hu, hf⟩ := h.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  exact ((hf.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt (hv.mem_nhds hxv)



namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}

private theorem continuousAt_chartSpeedC2 {η : ℝ → E} {t : ℝ} (hη : ContDiffAt ℝ 1 η t)
    (ht : η t ∈ e.target) : ContinuousAt (S.chartSpeedC2 e he η) t := by
  have hU : η t ∈ (S.metric e he).U := by rw [S.domain]; exact ht
  have hg : ContinuousAt (fun s => (S.metric e he).g (η s)) t :=
    ContinuousAt.comp (g := (S.metric e he).g) (f := η)
      ((S.metric e he).contDiffAt_g hU).continuousAt hη.continuousAt
  have hd := continuousAt_deriv_of_c1 hη
  exact ((hg.clm_apply hd).clm_apply hd).neg.sqrt



private theorem fderiv_expRead_zero (hZ : ExpZeroProps S e x₀ ρ) {x : E} (hx : x ∈ Metric.ball x₀ ρ) :
    fderiv ℝ (S.expRead e x) 0 = ContinuousLinearMap.id ℝ E := (hZ.1 x hx).2.2.2.1.fderiv

/-- The radial velocity `P` at the log of a point of the ball. -/
private theorem log_radial (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x y : E} (hx : x ∈ Metric.ball x₀ r)
    (hy : y ∈ Metric.ball x₀ r) (hc : S.coneC e he x (Φ x y)) :
    S.coneC e he y (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y)) ∧
      (S.metric e he).g y (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y))
        (fderiv ℝ (S.expRead e x) (Φ x y) (Φ x y)) = (S.metric e he).g x (Φ x y) (Φ x y) := by
  have hV := radialVelocityProps hD hκ hL hR hG x (ball_r_sub hL hx) (Φ x y) (log_mem hL hx hy)
  have h1 := hV.2.2.2.2.1 hc
  have h2 := hV.2.2.1
  rw [log_exp hL hx hy] at h1 h2
  exact ⟨h1, h2⟩

/-- **Timelike piece from a base point.** -/
private theorem __p2m_sourceProof_ff16da6bf6182a75 (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {a b : ℝ}
    (hab : a < b) (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc a b, S.coneT e he (η t) (deriv η t))
    (h0 : S.coneC0 e he x (Φ x (η a))) :
    (∀ t ∈ Ioc a b, S.coneT e he x (Φ x (η t))) ∧
      ∫ t in a..b, S.chartSpeedC2 e he η t ≤
        Real.sqrt (-((S.metric e he).g x (Φ x (η b)) (Φ x (η b)))) -
          Real.sqrt (-((S.metric e he).g x (Φ x (η a)) (Φ x (η a)))) := by
  classical
  set w : ℝ → E := fun t => Φ x (η t)
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (w t) (w t)
  set P : ℝ → E := fun t => fderiv ℝ (S.expRead e x) (w t) (w t)
  have hxρ : x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx
  have hxt : x ∈ e.target := hD.1 hxρ
  have hbx : IsLorentzian ((S.metric e he).g x) := isLorentzian_target hxt
  have hTx : (S.metric e he).g x (S.timeField e he x) (S.timeField e he x) < 0 :=
    timeField_neg_target hxt
  have hWt : ∀ t ∈ Icc a b, η t ∈ e.target := fun t ht => hD.1 (ball_r_sub hL (hW t ht))
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hwd : ∀ t ∈ Icc a b, ∃ w', HasDerivAt w w' t ∧
      deriv η t = fderiv ℝ (S.expRead e x) (w t) w' := fun t ht =>
    hasDerivAt_log hL hx (hW t ht) (hd t ht)
  have hwc : ∀ t ∈ Icc a b, ContinuousAt w t := fun t ht => by
    obtain ⟨w', h, -⟩ := hwd t ht; exact h.continuousAt
  have hQd : ∀ t ∈ Icc a b, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t) (P t)) t :=
    fun t ht => hasDerivAt_logQ hD hL hG hx (hW t ht) (hd t ht)
  have hexp : ∀ t ∈ Icc a b, S.expRead e x (w t) = η t := fun t ht => log_exp hL hx (hW t ht)
  have hQneg : ∀ t ∈ Icc a b, S.coneC e he x (w t) →
      2 * (S.metric e he).g (η t) (deriv η t) (P t) < 0 := by
    intro t ht hc
    obtain ⟨hP, -⟩ := log_radial hD hκ hL hR hG hx (hW t ht) hc
    have := coneT_inner_neg (hWt t ht) (hcone t ht) hP
    linarith
  -- Step 1: future timelike just after `a`
  have hstart : ∀ᶠ t in 𝓝[>] a, S.coneT e he x (w t) := by
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    by_cases hw0 : w a = 0
    · obtain ⟨w', hw', hdη⟩ := hwd a ha
      rw [hw0, fderiv_expRead_zero hZ hxρ] at hdη
      have hηa : η a = x := by rw [← hexp a ha, hw0, expRead_zero hZ hxρ]
      have hw'T : S.coneT e he x w' := by
        have := hcone a ha
        rw [hdη, hηa] at this
        simpa using this
      have hsl := hw'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
      filter_upwards [hsl.eventually ((isOpen_coneT (S := S) (he := he) x).mem_nhds hw'T),
        self_mem_nhdsWithin] with t ht hta
      have hta' : 0 < t - a := sub_pos.2 hta
      have : w t = (t - a) • slope w a t := by
        rw [slope_def_module, smul_smul, mul_inv_cancel₀ hta'.ne', one_smul, hw0, sub_zero]
      rw [this]; exact coneT_smul hta' ht
    · have hca : S.coneC e he x (w a) := coneC_of_c0 h0 hw0
      have hsl := (hQd a ha).tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
      have hQa := hQneg a ha hca
      have hT : ∀ᶠ t in 𝓝 a, (S.metric e he).g x (S.timeField e he x) (w t) < 0 :=
        ((continuous_const.clm_apply continuous_id).continuousAt.comp (hwc a ha)).eventually
          (gt_mem_nhds (coneC_time_neg hxt hca))
      filter_upwards [hsl.eventually (gt_mem_nhds hQa), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hT] with t ht hta hTt
      refine ⟨?_, hTt⟩
      have hta' : 0 < t - a := sub_pos.2 hta
      have : Q t - Q a < 0 := by
        rw [slope_def_field] at ht
        exact (div_neg_iff.1 ht).resolve_left (fun h => by linarith [h.2]) |>.1
      have := h0.1
      show Q t < 0
      linarith
  obtain ⟨u₀, hu₀, hu₀s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hstart
  -- Step 2: future timelike on all of `(a,b]`
  have hall : ∀ t ∈ Ioc a b, S.coneT e he x (w t) := by
    by_contra hcon
    push Not at hcon
    set Bad := {t | t ∈ Ioc a b ∧ ¬ S.coneT e he x (w t)}
    have hne : Bad.Nonempty := by
      obtain ⟨t, ht, hnt⟩ := hcon; exact ⟨t, ht, hnt⟩
    have hbdd : BddBelow Bad := ⟨a, fun t ht => ht.1.1.le⟩
    set ts := sInf Bad
    have hlow : ∀ t ∈ Bad, u₀ ≤ t := fun t ht => by
      by_contra hlt; push Not at hlt
      exact ht.2 (hu₀s ⟨ht.1.1, hlt⟩)
    have hts_ge : u₀ ≤ ts := le_csInf hne hlow
    have hats : a < ts := lt_of_lt_of_le hu₀ hts_ge
    have htsb : ts ≤ b := by
      obtain ⟨t, ht⟩ := hne; exact (csInf_le hbdd ht).trans ht.1.2
    have htsI : ts ∈ Icc a b := ⟨hats.le, htsb⟩
    have hgood : ∀ t ∈ Ioo a ts, S.coneT e he x (w t) := by
      intro t ht
      by_contra hnt
      exact absurd (csInf_le hbdd ⟨⟨ht.1, ht.2.le.trans htsb⟩, hnt⟩) (not_le.2 ht.2)
    set t₁ := (a + ts) / 2
    have ht₁ : t₁ ∈ Ioo a ts := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
    have hanti : AntitoneOn Q (Icc t₁ ts) := by
      have hsub : ∀ t ∈ Icc t₁ ts, t ∈ Icc a b := fun t ht =>
        ⟨ht₁.1.le.trans ht.1, ht.2.trans htsb⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht =>
        (hQd t (hsub t ht)).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        exact (hQd t (hsub t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have htI := hsub t (Ioo_subset_Icc_self ht)
        rw [(hQd t htI).deriv]
        exact (hQneg t htI (hgood t ⟨ht₁.1.trans ht.1, ht.2⟩).coneC).le
    have hQts : Q ts < 0 :=
      lt_of_le_of_lt (hanti ⟨le_rfl, ht₁.2.le⟩ ⟨ht₁.2.le, le_rfl⟩ ht₁.2.le) (hgood t₁ ht₁).1
    have hTts : (S.metric e he).g x (S.timeField e he x) (w ts) < 0 := by
      have hle : (S.metric e he).g x (S.timeField e he x) (w ts) ≤ 0 := by
        have hc : ContinuousAt (fun t => (S.metric e he).g x (S.timeField e he x) (w t)) ts :=
          (continuous_const.clm_apply continuous_id).continuousAt.comp (hwc ts htsI)
        refine le_of_tendsto (x := 𝓝[<] ts) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsLT hats] with t ht
        exact (hgood t ht).2.le
      exact lt_of_le_of_ne hle (SG27Cone.T_ne_of_causal hbx hTx hQts.le (by
        rintro h; simp [Q, h] at hQts))
    have htsT : S.coneT e he x (w ts) := ⟨hQts, hTts⟩
    have hev : ∀ᶠ t in 𝓝 ts, S.coneT e he x (w t) :=
      (hwc ts htsI).eventually ((isOpen_coneT (S := S) (he := he) x).mem_nhds htsT)
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 hev
    have : ts + δ ≤ ts := by
      refine le_csInf hne fun t ht => ?_
      by_contra hlt; push Not at hlt
      have hts_t : ts ≤ t := csInf_le hbdd ht
      exact ht.2 (hδb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  refine ⟨hall, ?_⟩
  -- Step 3: length
  set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in a..t, S.chartSpeedC2 e he η s
  have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc a b) := fun t ht =>
    (continuousAt_chartSpeedC2 (hη t ht) (hWt t ht)).continuousWithinAt
  have hint : ∀ t ∈ Icc a b, IntervalIntegrable (S.chartSpeedC2 e he η) volume a t :=
    fun t ht => (hsc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFc : ContinuousOn F (Icc a b) := by
    refine ContinuousOn.sub (fun t ht => ((hQd t ht).continuousAt.neg.sqrt).continuousWithinAt) ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := S.chartSpeedC2 e he η) (a := a) (b := b)
      (by rw [uIcc_of_le hab.le]; exact hsc.integrableOn_Icc)
    rwa [uIcc_of_le hab.le] at this
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F
      ((-(2 * (S.metric e he).g (η t) (deriv η t) (P t))) / (2 * Real.sqrt (-Q t)) -
        S.chartSpeedC2 e he η t) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hQt : Q t < 0 := (hall t ⟨ht.1, ht.2.le⟩).1
    have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 hQt).ne'
    have h2 := intervalIntegral.integral_hasDerivAt_right (hint t htI)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hsc.mono Ioo_subset_Icc_self) t ht)
      (continuousAt_chartSpeedC2 (hη t htI) (hWt t htI))
    exact h1.sub h2
  have hFnn : ∀ t ∈ Ioo a b, 0 ≤ (-(2 * (S.metric e he).g (η t) (deriv η t) (P t))) /
      (2 * Real.sqrt (-Q t)) - S.chartSpeedC2 e he η t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have hct := hall t ⟨ht.1, ht.2.le⟩
    obtain ⟨hP, hPP⟩ := log_radial hD hκ hL hR hG hx (hW t htI) hct.coneC
    have hηt : η t ∈ e.target := hWt t htI
    have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηt
    have hPt : (S.metric e he).g (η t) (P t) (P t) < 0 := by
      show (S.metric e he).g (η t) (fderiv ℝ (S.expRead e x) (w t) (w t))
        (fderiv ℝ (S.expRead e x) (w t) (w t)) < 0
      rw [hPP]; exact hct.1
    have hcs := SG27Cone.reverse_cs hb (timeField_neg_target hηt) (P := P t) (v := deriv η t) hPt
    have hneg : (S.metric e he).g (η t) (deriv η t) (P t) < 0 := by
      linarith [hQneg t htI hct.coneC]
    have hsym : (S.metric e he).g (η t) (P t) (deriv η t) =
        (S.metric e he).g (η t) (deriv η t) (P t) := hb.symm _ _
    have hPP' : (S.metric e he).g (η t) (P t) (P t) = Q t := hPP
    rw [hsym, hPP'] at hcs
    set q := -Q t
    have hq : 0 < q := by simp only [q]; linarith [hct.1]
    set G := -(S.metric e he).g (η t) (deriv η t) (deriv η t)
    have hG : 0 < G := by simp only [G]; linarith [(hcone t htI).1]
    have hsq : Real.sqrt q * S.chartSpeedC2 e he η t ≤
        -(S.metric e he).g (η t) (deriv η t) (P t) := by
      rw [show S.chartSpeedC2 e he η t = Real.sqrt G from rfl, ← Real.sqrt_mul hq.le]
      rw [show -(S.metric e he).g (η t) (deriv η t) (P t) =
          Real.sqrt (((S.metric e he).g (η t) (deriv η t) (P t)) ^ 2) by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg]]
      exact Real.sqrt_le_sqrt (by simp only [q, G]; nlinarith)
    have hsqpos : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith
  have hmono : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht; exact (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht; rw [(hFd t ht).deriv]; exact hFnn t ht
  have := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  simp only [F, intervalIntegral.integral_same, sub_zero] at this
  linarith















end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_ff16da6bf6182a75) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_ff16da6bf6182a75

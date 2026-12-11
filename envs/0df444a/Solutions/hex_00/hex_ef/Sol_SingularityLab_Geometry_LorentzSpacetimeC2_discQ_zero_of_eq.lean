-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.discQ_zero_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:19:18.614756+00:00
-- url     : https://prove2.me/submissions/52cf67de-251a-44b8-a249-694c94a42ca7

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_83.hex_86.Def_SingularityLab_C2Context_Geometry_C2CausalDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_8f.hex_49.Def_SingularityLab_C2Context_Geometry_C2ConjDefs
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
import Definitions.hex_59.hex_97.Def_SingularityLab_C2ProofContext_Geometry_C2CausalMain
import Definitions.hex_61.hex_66.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPW
import Definitions.hex_04.hex_43.Def_SingularityLab_C2ProofContext_Geometry_C2CausalPiece
import Definitions.hex_95.hex_ec.Def_SingularityLab_C2ProofContext_Geometry_C2CausalRadial
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_cd.hex_67.Def_SingularityLab_C2ProofContext_Geometry_C2ConjDefs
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
import Definitions.hex_f4.hex_c6.Def_SingularityLab_C2ProofContext_Geometry_SG24Spec
import Definitions.hex_9e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG26Spec
import Definitions.hex_92.hex_5b.Def_SingularityLab_C2ProofContext_Geometry_SG27Spec
import Definitions.hex_5e.hex_a0.Def_SingularityLab_C2ProofContext_Geometry_SG28Sat
import Definitions.hex_d7.hex_99.Def_SingularityLab_C2ProofContext_Geometry_SG28Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_8b.hex_0b.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_discQ_eq_zero
import Theorems.hex_55.hex_a0.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rho_deriv_nonneg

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
namespace SingularityLab.Geometry.SG28Spec
end SingularityLab.Geometry.SG28Spec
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



namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}













/-- If the single-piece comparison is attained on `[c,d]` and the log is strictly timelike on
`(c,d)`, then the reverse-Cauchy–Schwarz discriminant vanishes on `(c,d)`. -/
private theorem __p2m_sourceProof_4b2482535e5fa720 (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hL : ExpLogProps S e x₀ ρ r Φ) (hR : ExpRadialProps S e x₀ ρ)
    (hG : ExpGaussProps S e he x₀ ρ κ) {x : E} (hx : x ∈ Metric.ball x₀ r)
    {η : ℝ → E} {c d : ℝ} (hcd : c < d)
    (hη : ∀ t ∈ Icc c d, ContDiffAt ℝ 1 η t)
    (hW : ∀ t ∈ Icc c d, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc c d, S.coneC0 e he (η t) (deriv η t))
    (hT : ∀ t ∈ Ioc c d, S.coneT e he x (Φ x (η t)))
    (heq : ∫ t in c..d, S.chartSpeedC2 e he η t =
      Real.sqrt (-((S.metric e he).g x (Φ x (η d)) (Φ x (η d)))) -
        Real.sqrt (-((S.metric e he).g x (Φ x (η c)) (Φ x (η c))))) :
    ∀ t ∈ Ioo c d, discQ (S := S) (e := e) (he := he) (Φ := Φ) x η t = 0 := by
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (Φ x (η t)) (Φ x (η t)) with hQ_def
  have hWt : ∀ t ∈ Icc c d, η t ∈ e.target := fun t ht => hD.1 (ball_r_sub hL (hW t ht))
  have hQd : ∀ t ∈ Icc c d, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t)
      (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t)))) t := by
    intro t ht
    have h := hasDerivAt_logQ hD hL hG (x := x) (η := η)
      hx (hW t ht) ((hη t ht).differentiableAt (by norm_num))

    exact h



  have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc c d) := fun t ht =>
    (continuousAt_chartSpeedC2 (hη t ht) (hWt t ht)).continuousWithinAt
  set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in c..t, S.chartSpeedC2 e he η s with hF_def
  have hint : ∀ t ∈ Icc c d, IntervalIntegrable (S.chartSpeedC2 e he η) volume c t :=
    fun t ht => (hsc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hFd : ∀ t ∈ Ioo c d, HasDerivAt F
      ((-(2 * (S.metric e he).g (η t) (deriv η t)
        (fderiv ℝ (S.expRead e x) (Φ x (η t)) (Φ x (η t))))) /
        (2 * Real.sqrt (-Q t)) - S.chartSpeedC2 e he η t) t := by
    intro t ht
    have htI := Ioo_subset_Icc_self ht
    have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 (hT t ⟨ht.1, ht.2.le⟩).1).ne'
    have h2 := intervalIntegral.integral_hasDerivAt_right (hint t htI)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hsc.mono Ioo_subset_Icc_self) t ht)
      (continuousAt_chartSpeedC2 (hη t htI) (hWt t htI))
    exact h1.sub h2
  have hFc : ContinuousOn F (Icc c d) := by
    refine ContinuousOn.sub (fun t ht => ((hQd t ht).continuousAt.neg.sqrt).continuousWithinAt) ?_
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := S.chartSpeedC2 e he η) (a := c) (b := d)
      (by rw [uIcc_of_le hcd.le]; exact hsc.integrableOn_Icc)
    rwa [uIcc_of_le hcd.le] at this
  have hmono : MonotoneOn F (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht; exact (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [HasDerivAt.deriv (f := F) (hFd t ht)]
      have htI : t ∈ Icc c d := Ioo_subset_Icc_self ht
      exact rho_deriv_nonneg hD hκ hL hR hG (x := x) (η := η) (t := t)
        hx (hW t htI) (hT t ⟨ht.1, ht.2.le⟩) (hcone t htI)



  have hFcd : F c = F d := by
    simp only [hF_def, intervalIntegral.integral_same, sub_zero]
    rw [heq]
    ring
  have hconst : ∀ t ∈ Icc c d, F t = F c := fun t ht =>
    le_antisymm (hFcd ▸ hmono ht ⟨hcd.le, le_rfl⟩ ht.2) (hmono ⟨le_rfl, hcd.le⟩ ht ht.1)
  intro t ht
  have hev : F =ᶠ[𝓝 t] fun _ => F c :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hconst s (Ioo_subset_Icc_self hs)
  have h0 := (hFd t ht).unique ((hasDerivAt_const t (F c)).congr_of_eventuallyEq hev)
  have htI : t ∈ Icc c d := Ioo_subset_Icc_self ht
  exact discQ_eq_zero hD hκ hL hR hG (x := x) (η := η) (t := t) hx (hW t htI)
    (hT t ⟨ht.1, ht.2.le⟩) (hcone t htI) h0






end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_4b2482535e5fa720) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_4b2482535e5fa720

-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.piece_causal
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:19:18.903465+00:00
-- url     : https://prove2.me/submissions/120e89fe-1d7f-4e64-b4aa-ac7c75911dc7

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
import Theorems.hex_4b.hex_e0.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_eventually_coneT_of_zero
import Theorems.hex_35.hex_e0.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_piece_timelike_log
import Theorems.hex_b0.hex_12.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialVelocityProps
import Theorems.hex_55.hex_a0.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rho_deriv_nonneg
import Theorems.hex_a1.hex_37.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_timelike_perturbation
import Theorems.hex_02.hex_f5.Thm_SingularityLab_Geometry_SG27Cone_inner_nonpos_of_causal
import Theorems.hex_be.hex_47.Thm_SingularityLab_Geometry_SG27Cone_parallel_of_inner_zero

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











end SG27Cone

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}





private theorem coneT.c0 {y u : E} (h : S.coneT e he y u) : S.coneC0 e he y u := ⟨h.1.le, h.2.le⟩







private theorem coneC_of_c0 {y u : E} (h : S.coneC0 e he y u) (hu : u ≠ 0) : S.coneC e he y u :=
  ⟨hu, h⟩

private theorem coneT_of_c0 {y u : E} (hy : y ∈ e.target) (h : S.coneC0 e he y u)
    (hlt : (S.metric e he).g y u u < 0) : S.coneT e he y u := by
  have hu : u ≠ 0 := by rintro rfl; simp at hlt
  exact ⟨hlt, coneC_time_neg hy (coneC_of_c0 h hu)⟩







private theorem isClosed_coneC0 (y : E) : IsClosed {u : E | S.coneC0 e he y u} := by
  have h1 : Continuous fun u : E => (S.metric e he).g y u u := by fun_prop
  have h2 : Continuous fun u : E => (S.metric e he).g y (S.timeField e he y) u := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)



/-- Two future vectors at the same reading: `g(u,v) ≤ 0`. -/
private theorem coneC0_inner_nonpos {y u v : E} (hy : y ∈ e.target) (hu : S.coneC0 e he y u)
    (hv : S.coneC0 e he y v) : (S.metric e he).g y u v ≤ 0 :=
  SG27Cone.inner_nonpos_of_causal (isLorentzian_target hy) (timeField_neg_target hy)
    hu.1 hu.2 hv.1 hv.2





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

private theorem aeEq_uIoc_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : EqOn f g (Ioo a b)) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h)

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















/-- **Causal piece from a base point** (null and zero velocities, zero/null/timelike initial
log): closed-cone propagation, `Q` antitone, length comparison. -/
private theorem __p2m_sourceProof_e8e850f703fd164e (hD : ExpDomainProps S e x₀ ρ κ) (hκ : 0 < κ)
    (hZ : ExpZeroProps S e x₀ ρ) (hL : ExpLogProps S e x₀ ρ r Φ)
    (hR : ExpRadialProps S e x₀ ρ) (hG : ExpGaussProps S e he x₀ ρ κ)
    {T₀ : E} (hT₀ : ∀ y ∈ Metric.ball x₀ r, S.coneT e he y T₀)
    {x : E} (hx : x ∈ Metric.ball x₀ r) {η : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hη : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 η t) (hW : ∀ t ∈ Icc a b, η t ∈ Metric.ball x₀ r)
    (hcone : ∀ t ∈ Icc a b, S.coneC0 e he (η t) (deriv η t))
    (h0 : S.coneC0 e he x (Φ x (η a))) :
    (∀ t ∈ Icc a b, S.coneC0 e he x (Φ x (η t))) ∧
      AntitoneOn (fun t => (S.metric e he).g x (Φ x (η t)) (Φ x (η t))) (Icc a b) ∧
      ∫ t in a..b, S.chartSpeedC2 e he η t ≤
        Real.sqrt (-((S.metric e he).g x (Φ x (η b)) (Φ x (η b)))) -
          Real.sqrt (-((S.metric e he).g x (Φ x (η a)) (Φ x (η a)))) := by
  classical
  set w : ℝ → E := fun t => Φ x (η t)
  set Q : ℝ → ℝ := fun t => (S.metric e he).g x (w t) (w t)
  set P : ℝ → E := fun t => fderiv ℝ (S.expRead e x) (w t) (w t)
  have hxρ : x ∈ Metric.ball x₀ ρ := ball_r_sub hL hx
  have hxt : x ∈ e.target := hD.1 hxρ
  have hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ η t := fun t ht =>
    (hη t ht).differentiableAt (by norm_num)
  have hQd : ∀ t ∈ Icc a b, HasDerivAt Q (2 * (S.metric e he).g (η t) (deriv η t) (P t)) t :=
    fun t ht => hasDerivAt_logQ hD hL hG hx (hW t ht) (hd t ht)
  have hWt : Metric.ball x₀ r ⊆ e.target := fun y hy => hD.1 (ball_r_sub hL hy)
  -- (1) cone membership, by timelike approximation on short subintervals
  obtain ⟨h, hh, δ₀, hδ₀, hpert⟩ := timelike_perturbation hab hη Metric.isOpen_ball hWt hW hcone
    hT₀
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc a b, t ≤ a + n * h → S.coneC0 e he x (w t) := by
    intro n
    induction n with
    | zero =>
      intro t ht htn
      have : t = a := le_antisymm (by simpa using htn) ht.1
      rw [this]; exact h0
    | succ n ih =>
      intro t ht htn
      by_cases hle : t ≤ a + n * h
      · exact ih t ht hle
      push Not at hle
      set a' := a + n * h
      have ha'a : a ≤ a' := le_add_of_nonneg_right (by positivity)
      have ha' : a' ∈ Icc a b := ⟨ha'a, hle.le.trans ht.2⟩
      have hwa' := ih a' ha' le_rfl
      have hth : t ≤ a' + h := by simp only [a']; push_cast at htn; linarith
      have hlim : Tendsto (fun δ => Φ x (η t + (δ * (t - a')) • T₀)) (𝓝[>] 0) (𝓝 (w t)) := by
        have hc : ContinuousAt (fun q : E × E => Φ q.1 q.2) (x, η t) :=
          (contDiffAt_log hL hx (hW t ht)).continuousAt
        have hc2 : Continuous fun δ : ℝ => (x, η t + (δ * (t - a')) • T₀) := by fun_prop
        have := (ContinuousAt.comp_of_eq (g := fun q : E × E => Φ q.1 q.2) hc
          (hc2.continuousAt (x := (0 : ℝ))) (by simp)).tendsto
        simp only [Function.comp_def, zero_mul, zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (isClosed_coneC0 (S := S) (he := he) x).mem_of_tendsto hlim ?_
      filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ
      set ηδ : ℝ → E := fun s => η s + (δ * (s - a')) • T₀
      have hsub : ∀ s ∈ Icc a' t, s ∈ Icc a b := fun s hs => ⟨ha'a.trans hs.1, hs.2.trans ht.2⟩
      have hderiv : ∀ s ∈ Icc a' t, deriv ηδ s = deriv η s + δ • T₀ := fun s hs => by
        have h1 := (hd s (hsub s hs)).hasDerivAt
        have h2 : HasDerivAt (fun s : ℝ => (δ * (s - a')) • T₀) (δ • T₀) s := by
          simpa using (((hasDerivAt_id s).sub_const a').const_mul δ).smul_const T₀
        exact (h1.add h2).deriv
      have hηδ : ∀ s ∈ Icc a' t, ContDiffAt ℝ 1 ηδ s := fun s hs =>
        (hη s (hsub s hs)).add (by fun_prop)
      have hpiece := piece_timelike_log hD hκ hZ hL hR hG hx hle hηδ
        (fun s hs => (hpert a' ha' δ hδ s (hsub s hs) hs.1 (hs.2.trans hth)).1)
        (fun s hs => by rw [hderiv s hs]; exact (hpert a' ha' δ hδ s (hsub s hs) hs.1
          (hs.2.trans hth)).2)
        (by simpa [ηδ] using hwa')
      exact (hpiece.1 t ⟨hle, le_rfl⟩).c0
  have hcb : ∀ t ∈ Icc a b, S.coneC0 e he x (w t) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / h)
    refine hstep n t ht ?_
    have : b - a ≤ n * h := by rwa [div_le_iff₀ hh] at hn
    linarith [ht.2]
  -- (2) `Q` is antitone
  have hQnp : ∀ t ∈ Icc a b, 2 * (S.metric e he).g (η t) (deriv η t) (P t) ≤ 0 := by
    intro t ht
    by_cases hw0 : w t = 0
    · simp [P, hw0]
    obtain ⟨hP, -⟩ := log_radial hD hκ hL hR hG hx (hW t ht) (coneC_of_c0 (hcb t ht) hw0)
    have := coneC0_inner_nonpos (hWt (hW t ht)) (hcone t ht) hP.2
    linarith
  have hanti : AntitoneOn Q (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht =>
      (hQd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hQd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hQd t (Ioo_subset_Icc_self ht)).deriv]; exact hQnp t (Ioo_subset_Icc_self ht)
  refine ⟨hcb, hanti, ?_⟩
  -- (3) proper time
  have hsc : ContinuousOn (S.chartSpeedC2 e he η) (Icc a b) := fun t ht =>
    (continuousAt_chartSpeedC2 (hη t ht) (hWt (hW t ht))).continuousWithinAt
  have hmonoF : ∀ c ∈ Icc a b, (∀ t ∈ Ioc c b, Q t < 0) →
      ∫ t in c..b, S.chartSpeedC2 e he η t ≤ Real.sqrt (-Q b) - Real.sqrt (-Q c) := by
    intro c hc hQc
    rcases eq_or_lt_of_le hc.2 with hcb' | hcb'
    · subst hcb'; simp
    set F : ℝ → ℝ := fun t => Real.sqrt (-Q t) - ∫ s in c..t, S.chartSpeedC2 e he η s
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
    have hint : ∀ t ∈ Icc c b, IntervalIntegrable (S.chartSpeedC2 e he η) volume c t :=
      fun t ht => ((hsc.mono hsub).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    have hFc : ContinuousOn F (Icc c b) := by
      refine ContinuousOn.sub (fun t ht =>
        ((hQd t (hsub ht)).continuousAt.neg.sqrt).continuousWithinAt) ?_
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (f := S.chartSpeedC2 e he η) (a := c) (b := b)
        (by rw [uIcc_of_le hc.2]; exact (hsc.mono hsub).integrableOn_Icc)
      rwa [uIcc_of_le hc.2] at this
    have hmono : MonotoneOn F (Icc c b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hFc (fun t ht => ?_) (fun t ht => ?_)
      · rw [interior_Icc] at ht
        have htI : t ∈ Icc a b := hsub (Ioo_subset_Icc_self ht)
        have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 (hQc t ⟨ht.1, ht.2.le⟩)).ne'
        have h2 := intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            ((hsc.mono hsub).mono Ioo_subset_Icc_self) t ht)
          (continuousAt_chartSpeedC2 (hη t htI) (hWt (hW t htI)))
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have htI : t ∈ Icc a b := hsub (Ioo_subset_Icc_self ht)
        have hQt := hQc t ⟨ht.1, ht.2.le⟩
        have h1 := ((hQd t htI).neg).sqrt (neg_pos.2 hQt).ne'
        have h2 := intervalIntegral.integral_hasDerivAt_right (hint t (Ioo_subset_Icc_self ht))
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            ((hsc.mono hsub).mono Ioo_subset_Icc_self) t ht)
          (continuousAt_chartSpeedC2 (hη t htI) (hWt (hW t htI)))
        rw [HasDerivAt.deriv (f := F) (h1.sub h2)]
        exact rho_deriv_nonneg hD hκ hL hR hG hx (hW t htI)
          (coneT_of_c0 hxt (hcb t htI) hQt) (hcone t htI)
    have := hmono ⟨le_rfl, hc.2⟩ ⟨hc.2, le_rfl⟩ hc.2
    simp only [F, intervalIntegral.integral_same, sub_zero] at this
    linarith
  have hQa : Q a ≤ 0 := (hcb a ⟨le_rfl, hab⟩).1
  rcases lt_or_eq_of_le hQa with hQa' | hQa'
  · exact hmonoF a ⟨le_rfl, hab⟩ fun t ht =>
      lt_of_le_of_lt (hanti ⟨le_rfl, hab⟩ ⟨ht.1.le, ht.2⟩ ht.1.le) hQa'
  -- `Q a = 0`: the null initial segment `[a, t₀]` carries no proper time
  set Z := {t | t ∈ Icc a b ∧ Q t = 0}
  have hZc : IsClosed Z := by
    have : ContinuousOn Q (Icc a b) := fun t ht => (hQd t ht).continuousAt.continuousWithinAt
    have h' := this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    have hZeq : Z = Icc a b ∩ Q ⁻¹' {0} := by ext t; simp [Z]
    rw [hZeq]; exact h'
  have hZne : Z.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hQa'⟩
  have hZb : BddAbove Z := ⟨b, fun t ht => ht.1.2⟩
  set t₀ := sSup Z
  have ht₀Z : t₀ ∈ Z := hZc.csSup_mem hZne hZb
  have hZall : ∀ t ∈ Icc a t₀, Q t = 0 := fun t ht => by
    have h1 := hanti ⟨ht.1, ht.2.trans ht₀Z.1.2⟩ ht₀Z.1 ht.2
    have h2 := hanti ⟨le_rfl, hab⟩ ⟨ht.1, ht.2.trans ht₀Z.1.2⟩ ht.1
    rw [ht₀Z.2] at h1; rw [hQa'] at h2; linarith
  have hneg : ∀ t ∈ Ioc t₀ b, Q t < 0 := fun t ht => by
    have hta : t ∈ Icc a b := ⟨ht₀Z.1.1.trans ht.1.le, ht.2⟩
    refine lt_of_le_of_ne (hcb t hta).1 fun h0 => ?_
    exact absurd (le_csSup hZb ⟨hta, h0⟩) (not_le.2 ht.1)
  have hsp0 : ∀ t ∈ Ioo a t₀, S.chartSpeedC2 e he η t = 0 := by
    intro t ht
    have htI : t ∈ Icc a b := ⟨ht.1.le, ht.2.le.trans ht₀Z.1.2⟩
    have hQev : Q =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs =>
        hZall s ⟨hs.1.le, hs.2.le⟩
    have hQ0 : 2 * (S.metric e he).g (η t) (deriv η t) (P t) = 0 :=
      (hQd t htI).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hQev)
    have hηT := hWt (hW t htI)
    have hb : IsLorentzian ((S.metric e he).g (η t)) := isLorentzian_target hηT
    suffices hnull : (S.metric e he).g (η t) (deriv η t) (deriv η t) = 0 by
      simp [chartSpeedC2, hnull]
    by_cases hv0 : deriv η t = 0
    · simp [hv0]
    by_cases hw0 : w t = 0
    · by_contra hne
      have hT : S.coneT e he (η t) (deriv η t) :=
        coneT_of_c0 hηT (hcone t htI) (lt_of_le_of_ne (hcone t htI).1 hne)
      have hev := eventually_coneT_of_zero hZ hL hx (hW t htI) (hd t htI) hw0 hT
      obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT ht.2)).exists
      exact absurd (hZall s ⟨ht.1.le.trans hs2.1.le, hs2.2.le⟩) hs1.1.ne
    · obtain ⟨hP, -⟩ := log_radial hD hκ hL hR hG hx (hW t htI) (coneC_of_c0 (hcb t htI) hw0)
      exact (SG27Cone.parallel_of_inner_zero hb (timeField_neg_target hηT) (hcone t htI).1 hv0
        (coneC_time_neg hηT (coneC_of_c0 (hcone t htI) hv0)) hP.2.1 hP.1
        (coneC_time_neg hηT hP) (by linarith)).1
  have hI0 : ∫ t in a..t₀, S.chartSpeedC2 e he η t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))
      ((ae_restrict_iff' measurableSet_uIoc).1
        (aeEq_uIoc_of_eqOn_Ioo ht₀Z.1.1 hsp0))]
    simp
  have hρa : Real.sqrt (-Q a) = 0 := by rw [hQa']; simp
  have hρt₀ : Real.sqrt (-Q t₀) = 0 := by rw [ht₀Z.2]; simp
  have hrest := hmonoF t₀ ht₀Z.1 hneg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hsc.mono (Icc_subset_Icc le_rfl ht₀Z.1.2)).intervalIntegrable_of_Icc (μ := volume) ht₀Z.1.1)
    ((hsc.mono (Icc_subset_Icc ht₀Z.1.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht₀Z.1.2)
  show ∫ t in a..b, S.chartSpeedC2 e he η t ≤ Real.sqrt (-Q b) - Real.sqrt (-Q a)
  rw [← hsplit, hI0, hρa]; rw [hρt₀] at hrest; linarith

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_e8e850f703fd164e) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_e8e850f703fd164e

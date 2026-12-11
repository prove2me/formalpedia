-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.perturb_constants
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:37:51.523807+00:00
-- url     : https://prove2.me/submissions/560f7899-7578-4194-bbeb-3dfa36103fbc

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













private theorem coneC_of_c0 {y u : E} (h : S.coneC0 e he y u) (hu : u ≠ 0) : S.coneC e he y u :=
  ⟨hu, h⟩





private theorem coneC0_smul {y u : E} {l : ℝ} (hl : 0 ≤ l) (h : S.coneC0 e he y u) :
    S.coneC0 e he y (l • u) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]; nlinarith [h.1, mul_nonneg hl hl]
  · simp only [map_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos hl h.2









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

open ContinuousLinearMap Filter Topology Set MeasureTheory intervalIntegral SG26Spec SG27Spec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]





namespace LorentzSpacetimeC2



variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {x₀ : E} {ρ κ r : ℝ} {Φ : E → E → E}













/-- Constants for the perturbation estimate on a compact set `K ⊆ O ⊆ target`: the actual `C²`
metric is Lipschitz near `K` (bounded actual `Dg` on a compact thickening). -/
private theorem __p2m_sourceProof_f84ab010a9c7afb7 {K : Set E} (hK : IsCompact K) {O : Set E} (hO : IsOpen O)
    (hOt : O ⊆ e.target) (hKO : K ⊆ O) {T₀ : E} (hT₀ : ∀ y ∈ O, S.coneT e he y T₀) :
    ∃ ε₁ > 0, ∃ L ≥ 0, ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O) ∧
      (∀ y ∈ K, ∀ y' ∈ Metric.closedBall y ε₁,
        ‖(S.metric e he).g y' - (S.metric e he).g y‖ ≤ L * ‖y' - y‖) ∧
      (∀ y ∈ K, ∀ v, S.coneC0 e he y v → (S.metric e he).g y T₀ v ≤ -c₁ * ‖v‖) ∧
      (∀ y ∈ K, (S.metric e he).g y T₀ T₀ ≤ -c₂) := by
  classical
  set M := S.metric e he with hMdef
  have hOU : O ⊆ M.U := by rw [S.domain]; exact hOt
  obtain ⟨ε₁, hε₁, hth⟩ := hK.exists_cthickening_subset_open hO hKO
  have hball : ∀ y ∈ K, Metric.closedBall y ε₁ ⊆ O := fun y hy z hz =>
    hth (Metric.mem_cthickening_of_dist_le z y ε₁ K hy (Metric.mem_closedBall.1 hz))
  have hKth : IsCompact (Metric.cthickening ε₁ K) := hK.cthickening
  have hfc := (M.c2.continuousOn_fderiv_of_isOpen M.isOpen_U (by norm_num)).mono
    (hth.trans hOU)
  obtain ⟨C, hC⟩ := hKth.exists_bound_of_continuousOn hfc
  refine ⟨ε₁, hε₁, max C 0, le_max_right _ _, ?_⟩
  have hlip : ∀ y ∈ K, ∀ y' ∈ Metric.closedBall y ε₁, ‖M.g y' - M.g y‖ ≤ max C 0 * ‖y' - y‖ := by
    intro y hy y' hy'
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := Metric.closedBall y ε₁)
      (fun z hz => M.differentiableAt_g (hOU (hball y hy hz)))
      (fun z hz => (hC z (Metric.mem_cthickening_of_dist_le z y ε₁ K hy
        (Metric.mem_closedBall.1 hz))).trans (le_max_left _ _))
      (convex_closedBall y ε₁) (Metric.mem_closedBall_self hε₁.le) hy'
  set Cset := {p : E × E | p.1 ∈ K ∧ ‖p.2‖ = 1 ∧ S.coneC0 e he p.1 p.2}
  have hgc : ContinuousOn (fun p : E × E => M.g p.1) (K ×ˢ univ) := fun p hp =>
    ((M.contDiffAt_g (hOU (hKO hp.1))).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  have hTc : ContinuousOn (fun p : E × E => S.timeField e he p.1) (K ×ˢ univ) := fun p hp =>
    ((S.timeField_cont e he).continuousAt (e.open_target.mem_nhds (hOt (hKO hp.1)))).comp
      continuous_fst.continuousAt |>.continuousWithinAt
  have hCset : IsCompact Cset := by
    have hcl : IsClosed ((K ×ˢ Metric.sphere (0 : E) 1) ∩
        (fun p : E × E => (M.g p.1 p.2 p.2, M.g p.1 (S.timeField e he p.1) p.2)) ⁻¹'
          (Iic 0 ×ˢ Iic 0)) := by
      refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (hK.isClosed.prod Metric.isClosed_sphere)
        (isClosed_Iic.prod isClosed_Iic)
      have hsub : K ×ˢ Metric.sphere (0 : E) 1 ⊆ K ×ˢ univ := prod_mono le_rfl (subset_univ _)
      exact (((hgc.mono hsub).clm_apply continuousOn_snd).clm_apply continuousOn_snd).prodMk
        (((hgc.mono hsub).clm_apply (hTc.mono hsub)).clm_apply continuousOn_snd)
    refine (hK.prod (isCompact_sphere 0 1)).of_isClosed_subset ?_ ?_
    · convert hcl using 1
      ext p
      simp only [Cset, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_preimage, mem_Iic,
        mem_sphere_iff_norm, sub_zero, coneC0]
      tauto
    · rintro p ⟨h1, h2, -⟩; exact ⟨h1, by simpa using h2⟩
  have hneg : ∀ p ∈ Cset, M.g p.1 T₀ p.2 < 0 := by
    rintro ⟨y, v⟩ ⟨hy, hv1, hcb⟩
    have hyt := hOt (hKO hy)
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    exact coneT_inner_neg hyt (hT₀ y (hKO hy)) (coneC_of_c0 hcb hv0)
  obtain ⟨c₁, hc₁, hc₁b⟩ : ∃ c₁ > 0, ∀ p ∈ Cset, M.g p.1 T₀ p.2 ≤ -c₁ := by
    rcases Cset.eq_empty_or_nonempty with he' | hne
    · exact ⟨1, one_pos, fun p hp => by rw [he'] at hp; simp at hp⟩
    · have hfc' : ContinuousOn (fun p : E × E => M.g p.1 T₀ p.2) Cset :=
        ((hgc.mono fun p hp => ⟨hp.1, mem_univ _⟩).clm_apply continuousOn_const).clm_apply
          continuousOn_snd
      obtain ⟨p, hp, hmax⟩ := hCset.exists_isMaxOn hne hfc'
      exact ⟨-M.g p.1 T₀ p.2, by linarith [hneg p hp], fun q hq => by
        have := hmax hq; simp only [mem_ofPred_eq] at this; linarith⟩
  refine ⟨c₁, hc₁, ?_⟩
  obtain ⟨c₂, hc₂, hc₂b⟩ : ∃ c₂ > 0, ∀ y ∈ K, M.g y T₀ T₀ ≤ -c₂ := by
    rcases K.eq_empty_or_nonempty with he' | hne
    · exact ⟨1, one_pos, fun y hy => by rw [he'] at hy; simp at hy⟩
    · have hfc' : ContinuousOn (fun y => M.g y T₀ T₀) K := fun y hy =>
        (((M.contDiffAt_g (hOU (hKO hy))).continuousAt.clm_apply continuousAt_const).clm_apply
          continuousAt_const).continuousWithinAt
      obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne hfc'
      exact ⟨-M.g y T₀ T₀, by linarith [(hT₀ y (hKO hy)).1], fun z hz => by
        have := hmax hz; simp only [mem_ofPred_eq] at this; linarith⟩
  refine ⟨c₂, hc₂, hball, hlip, fun y hy v hv => ?_, hc₂b⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hmem : (y, ‖v‖⁻¹ • v) ∈ Cset :=
    ⟨hy, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'],
      coneC0_smul (inv_nonneg.2 hn.le) hv⟩
  have := hc₁b _ hmem
  simp only [map_smul, smul_eq_mul] at this
  have h2 : M.g y T₀ v = ‖v‖ * (‖v‖⁻¹ * M.g y T₀ v) := by field_simp
  rw [h2]; nlinarith











end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f84ab010a9c7afb7) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_f84ab010a9c7afb7

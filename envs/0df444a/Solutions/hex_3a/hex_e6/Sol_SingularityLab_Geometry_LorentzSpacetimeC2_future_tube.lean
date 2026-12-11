-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.future_tube
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:26:33.922703+00:00
-- url     : https://prove2.me/submissions/eee4cf7c-ddf4-4aec-9be5-ba7471ed8661

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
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
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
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
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_84.hex_16.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energyProps
import Theorems.hex_4e.hex_8f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_energy_zero
import Theorems.hex_e5.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialFamilyProps
import Theorems.hex_67.hex_f7.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radialP_zero
import Theorems.hex_96.hex_b2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_readings_continuousAt
import Theorems.hex_59.hex_15.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_variation_at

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

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem radialSlice_zero : S.radialSlice γ V 0 = γ := by
  funext t
  exact (S.maxGeo_spec (γ t) (V t) 0).2.1

private theorem radialCurve_zero (t : ℝ) : S.radialCurve γ V t 0 = γ t :=
  (S.maxGeo_spec (γ t) (V t) 0).2.1



variable (S)





/-- **§3 items 4–5** on a common `LocRep` box. -/
private theorem radialJacobiProps (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialJacobiProps S γ V η L R := by
  refine ⟨fun t ht s hs => ?_, fun t ht => ⟨?_, S.radialP_zero hγ hV hLR hbox hη ht⟩,
    fun e' he' s hs t ht hsrc => (S.radial_variation_at hγ hV hLR hbox hs ht he' hsrc).2,
    fun e' he' p hp hsrc => S.radial_readings_continuousAt hγ hV hη hLR hbox he' hp hsrc⟩
  · exact (S.radial_variation_at hγ hV hLR hbox hs ht (chart_mem_atlas E _)
      (mem_chart_source E _)).1
  · show vel (S.radialSlice γ V 0) t = vel γ t
    rw [radialSlice_zero]

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]



variable [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)



variable {S} {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}



variable (S)



/-- **Future-timelike tube** around `{0} × [a,b]`. -/
private theorem __p2m_sourceProof_a83ab7bf57d102ee (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) {a b : ℝ} (hLa : L < a) (hbR : b < R)
    (hab : a < b) (hunit : ∀ t ∈ Icc a b, S.gA γ (vel γ) (vel γ) t = -1)
    (hfut : ∀ t ∈ Icc a b, S.IsFutureVecC2 (γ t) (vel γ t)) :
    ∃ δ₀ > (0 : ℝ), δ₀ ≤ η ∧ ∀ s ∈ Ioo (-δ₀) δ₀, ∀ t ∈ Icc a b,
      S.energyDensity γ V s t < 0 ∧ S.IsFutureVecC2 (S.radialVar γ V s t) (S.radialU γ V t s) := by
  have hab_sub : Icc a b ⊆ Ioo L R := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hF := S.radialFamilyProps hγ hV hη hLR hbox
  have hE := S.energyProps hγ hV hη hLR hbox hLa hbR hab
  have hbo : IsOpen (Ioo (-η) η ×ˢ Ioo L R) := isOpen_Ioo.prod isOpen_Ioo
  set G : Set (ℝ × ℝ) := {p | S.energyDensity γ V p.1 p.2 < 0 ∧
    S.IsFutureVecC2 (S.radialVar γ V p.1 p.2) (S.radialU γ V p.2 p.1)} with hG_def
  have hsub : ({0} : Set ℝ) ×ˢ Icc a b ⊆ interior G := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rw [mem_singleton_iff] at hs
    subst hs
    set c := chartAt E (γ t) with hc_def
    have hc : c ∈ atlas E X := chart_mem_atlas E (γ t)
    have htc : γ t ∈ c.source := mem_chart_source E (γ t)
    have hp : ((0 : ℝ), t) ∈ Ioo (-η) η ×ˢ Ioo L R := ⟨⟨by linarith, hη⟩, hab_sub ht⟩
    have h0t : S.radialVar γ V 0 t = γ t := radialCurve_zero t
    have hsrc : S.radialVar γ V 0 t ∈ c.source := by rw [h0t]; exact htc
    have hcE : ContinuousAt (fun q : ℝ × ℝ => S.energyDensity γ V q.1 q.2) ((0 : ℝ), t) :=
      (hE.2.2.1 _ hp).continuousAt (hbo.mem_nhds hp)
    have he0 : S.energyDensity γ V 0 t < 0 := by
      rw [(S.energy_zero hγ hV hη hLR hbox (hab_sub ht)).1, hunit t ht]; norm_num
    have hFc : ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) ((0 : ℝ), t) :=
      (hF.2.1 _ hp).continuousAt (hbo.mem_nhds hp)
    have hx : ContinuousAt (fun q : ℝ × ℝ => c (S.radialVar γ V q.1 q.2)) ((0 : ℝ), t) :=
      ContinuousAt.comp (g := c) (f := fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2)
        (c.continuousAt hsrc) hFc
    have hmem : c (S.radialVar γ V 0 t) ∈ (S.metric c hc).U := S.metric_mem_U hc hsrc
    have hg : ContinuousAt (fun q : ℝ × ℝ => (S.metric c hc).g (c (S.radialVar γ V q.1 q.2)))
        ((0 : ℝ), t) :=
      ContinuousAt.comp (g := (S.metric c hc).g) (f := fun q : ℝ × ℝ => c (S.radialVar γ V q.1 q.2))
        ((S.metric c hc).contDiffAt_g hmem).continuousAt hx
    have hT : ContinuousAt (fun q : ℝ × ℝ => S.timeField c hc (c (S.radialVar γ V q.1 q.2)))
        ((0 : ℝ), t) :=
      ContinuousAt.comp (g := S.timeField c hc) (f := fun q : ℝ × ℝ => c (S.radialVar γ V q.1 q.2))
        ((S.timeField_cont c hc).continuousAt (c.open_target.mem_nhds (c.map_source hsrc))) hx
    have hU := (S.radial_readings_continuousAt hγ hV hη hLR hbox hc hp hsrc).1
    have hfc := (hg.clm_apply hT).clm_apply hU
    have hfc0 : (S.metric c hc).g (c (S.radialVar γ V 0 t))
        (S.timeField c hc (c (S.radialVar γ V 0 t)))
        (rep c (S.radialCurve γ V t) (S.radialU γ V t) 0) < 0 := by
      have hr : rep c (S.radialCurve γ V t) (S.radialU γ V t) 0 = vel γ t := by
        simp only [rep]
        rw [show S.radialCurve γ V t 0 = γ t from h0t, trD_self htc]
        exact (S.radialJacobiProps hγ hV hη hLR hbox).2.1 t (hab_sub ht) |>.1
      rw [hr, h0t]
      exact hfut t ht
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hcE.eventually_lt continuousAt_const he0,
      hfc.eventually_lt continuousAt_const hfc0,
      hFc.preimage_mem_nhds (c.open_source.mem_nhds hsrc)] with q hqe hqf hqs
    refine ⟨hqe, ?_⟩
    have hvv : (S.met (S.radialVar γ V q.1 q.2)).g (chartAt E (S.radialVar γ V q.1 q.2)
        (S.radialVar γ V q.1 q.2)) (S.radialU γ V q.2 q.1) (S.radialU γ V q.2 q.1) < 0 := hqe
    have hv0 : S.radialU γ V q.2 q.1 ≠ 0 := fun h => by
      simp [h] at hvv

    exact (S.isFutureVecC2_iff_chart hvv.le hv0 hc hqs).2 hqf
  obtain ⟨u, v, hu, -, h0u, habv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hsub
  obtain ⟨δ₀, hδ₀, hδu⟩ := Metric.isOpen_iff.1 hu 0 (h0u (mem_singleton 0))
  refine ⟨min δ₀ η, lt_min hδ₀ hη, min_le_right _ _, fun s hs t ht => ?_⟩
  have hs0 : s ∈ Metric.ball (0 : ℝ) δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left δ₀ η], by linarith [hs.2, min_le_left δ₀ η]⟩
  have hmem : (s, t) ∈ G := interior_subset (huv ⟨hδu hs0, habv ht⟩)
  exact hmem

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

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_a83ab7bf57d102ee) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_a83ab7bf57d102ee

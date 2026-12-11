-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.phaseRead_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:37:52.164529+00:00
-- url     : https://prove2.me/submissions/994ecd4e-3371-4711-9ff0-370928d52671

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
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
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasDerivAt_prod_fst {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).1) σ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h



namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)











variable {M}



end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}















private theorem hasFDerivAt_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    HasFDerivAt (transition e e') (fderiv ℝ (transition e e') y) y :=
  ((transition_contDiffAt he he' hy).differentiableAt (by simp)).hasFDerivAt



variable {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X} {t₀ ε : ℝ} {V : Set (E × E)}
  {Φ : ℝ × (E × E) → E × E}

private theorem mem_target_of_flow (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E}
    (hz : z ∈ V) {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) : (Φ (t, z)).1 ∈ e.target := by
  have h := (hΦ.mem z hz t ht).1
  rwa [S.domain e he] at h

private theorem phaseCurve_mem (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ) {z : E × E} (hz : z ∈ V)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) :
    phaseCurve e Φ z t ∈ e.source ∧ e (phaseCurve e Φ z t) = (Φ (t, z)).1 :=
  ⟨e.map_target (mem_target_of_flow hΦ hz ht), e.right_inv (mem_target_of_flow hΦ hz ht)⟩



private theorem hasDerivAt_chart_phaseCurve (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {z : E × E} (hz : z ∈ V) {t : ℝ}
    (ht : t ∈ Ioo (t₀ - ε) (t₀ + ε)) (ht' : phaseCurve e Φ z t ∈ e'.source) :
    HasDerivAt (fun τ => e' (phaseCurve e Φ z τ))
      (fderiv ℝ (transition e e') (Φ (t, z)).1 (Φ (t, z)).2) t := by
  have hy : (Φ (t, z)).1 ∈ (transition e e').source := by
    rw [← (phaseCurve_mem hΦ hz ht).2]
    exact mem_transition_source (phaseCurve_mem hΦ hz ht).1 ht'
  have h := (hasFDerivAt_transition he he' hy).comp_hasDerivAt t
    (hasDerivAt_prod_fst (hΦ.ode z hz t ht))
  exact h



/-- **Output-chart phase readings are jointly `C¹`** and equal the actual transition of the chart
phase. -/
private theorem __p2m_sourceProof_087dec4bf8a114b0 (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {p : ℝ × (E × E)}
    (hp : p ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) (hpe : phaseCurve e Φ p.2 p.1 ∈ e'.source) :
    ContDiffAt ℝ 1 (fun q : ℝ × (E × E) => phaseRead e' (phaseCurve e Φ) q.2 q.1) p ∧
    phaseRead e' (phaseCurve e Φ) p.2 p.1 =
      (transition e e' (Φ p).1, fderiv ℝ (transition e e') (Φ p).1 (Φ p).2) := by
  set τ := transition e e'
  have hbox : IsOpen (Ioo (t₀ - ε) (t₀ + ε) ×ˢ V) := isOpen_Ioo.prod hΦ.isOpen
  have hy : (Φ p).1 ∈ τ.source := by
    rw [← (phaseCurve_mem hΦ hp.2 hp.1).2]
    exact mem_transition_source (phaseCurve_mem hΦ hp.2 hp.1).1 hpe
  -- the reading near `p` is `H ∘ Φ`
  have hval : ∀ q ∈ Ioo (t₀ - ε) (t₀ + ε) ×ˢ V, (Φ q).1 ∈ τ.source →
      phaseRead e' (phaseCurve e Φ) q.2 q.1 = (τ (Φ q).1, fderiv ℝ τ (Φ q).1 (Φ q).2) := by
    intro q hq hqτ
    have hqe : phaseCurve e Φ q.2 q.1 ∈ e'.source := by
      have h1 := (phaseCurve_mem hΦ hq.2 hq.1).2
      have h2 : (Φ q).1 ∈ e.target ∩ e.symm ⁻¹' e'.source := by
        simpa [τ, transition] using hqτ
      exact h2.2
    have hd := hasDerivAt_chart_phaseCurve hΦ he' hq.2 hq.1 hqe
    simp only [phaseRead, hd.deriv]
    rfl
  have hΦc : ContinuousAt Φ p := (hΦ.c1.continuousOn.continuousAt (hbox.mem_nhds hp))
  have hev : (fun q : ℝ × (E × E) => phaseRead e' (phaseCurve e Φ) q.2 q.1) =ᶠ[𝓝 p]
      fun q => (τ (Φ q).1, fderiv ℝ τ (Φ q).1 (Φ q).2) := by
    have hτ : (fun q => (Φ q).1) ⁻¹' τ.source ∈ 𝓝 p :=
      (continuous_fst.continuousAt.comp hΦc).preimage_mem_nhds (τ.open_source.mem_nhds hy)
    filter_upwards [hbox.mem_nhds hp, hτ] with q hq hqτ
    exact hval q hq hqτ
  refine ⟨?_, hval p hp hy⟩
  have hτc : ContDiffAt ℝ (⊤ : ℕ∞) τ (Φ p).1 := transition_contDiffAt he he' hy
  have hH1 : ContDiffAt ℝ 1 (fun y : E × E => τ y.1) (Φ p) :=
    (hτc.of_le (by exact_mod_cast le_top)).comp (Φ p) contDiffAt_fst
  have hH2 : ContDiffAt ℝ 1 (fun y : E × E => fderiv ℝ τ y.1 y.2) (Φ p) := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ τ) (Φ p).1 :=
      hτc.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
    exact (hD.comp (Φ p) contDiffAt_fst).clm_apply contDiffAt_snd
  have hH : ContDiffAt ℝ 1 (fun y : E × E => (τ y.1, fderiv ℝ τ y.1 y.2)) (Φ p) :=
    hH1.prodMk hH2
  have hΦd : ContDiffAt ℝ 1 Φ p := hΦ.c1.contDiffAt (hbox.mem_nhds hp)
  exact (hH.comp p hΦd).congr_of_eventuallyEq hev

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_087dec4bf8a114b0) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_087dec4bf8a114b0

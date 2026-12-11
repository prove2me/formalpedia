-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.variationJacobi_of_flow
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:18:43.455387+00:00
-- url     : https://prove2.me/submissions/d6852e39-a966-4b76-a6e9-2a0273842d21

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
import Theorems.hex_b3.hex_7f.Thm_SingularityLab_Geometry_LorentzMetricC2_variation_of_flow
import Theorems.hex_77.hex_c2.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_isJacobiAlong_iff_chart
import Theorems.hex_96.hex_f3.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_rep_covDA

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]





namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] {M : LorentzMetricC2 E}

/-- `covD` depends only on the eventual germ of the vector field. -/
private theorem covD_congr {γ V₁ V₂ : ℝ → E} {t : ℝ} (hV : V₁ =ᶠ[𝓝 t] V₂) :
    M.covD γ V₁ t = M.covD γ V₂ t := by
  simp only [covD, hV.deriv_eq, hV.self_of_nhds]

namespace ChartMapC3

variable (C : M.ChartMapC3) {y : E}





















end ChartMapC3

end LorentzMetricC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]











variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]











/-- `trD` is smooth along the chart (`y ↦ fderiv (transition e e') y` near `e x`). -/
private theorem differentiableAt_fderiv_transition {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {y : E} (hy : y ∈ (transition e e').source) :
    DifferentiableAt ℝ (fderiv ℝ (transition e e')) y :=
  ((transition_contDiffAt he he' hy).fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
    (by simp)



























private theorem differentiableAt_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    DifferentiableAt ℝ (fun s => e (γ s)) t :=
  (hasDerivAt_chart hγ he ht).differentiableAt





/-- Representatives in two charts differ by the transition derivative. -/
private theorem rep_eventuallyEq {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : ContinuousAt γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source) :
    rep e' γ V =ᶠ[𝓝 t] fun s => trD e e' (γ s) (rep e γ V s) := by
  filter_upwards [eventually_mem_source hγ ht, eventually_mem_source hγ ht'] with s hs hs'
  simp only [rep]
  rw [← trD_comp (chart_mem_atlas E (γ s)) he he' (mem_chart_source E (γ s)) hs hs']
  rfl

/-- Differentiability of a representative transfers between charts. -/
private theorem differentiableAt_rep {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    (ht : γ t ∈ e.source) (ht' : γ t ∈ e'.source)
    (hV : DifferentiableAt ℝ (rep e γ V) t) : DifferentiableAt ℝ (rep e' γ V) t := by
  have hD : DifferentiableAt ℝ (fun s => fderiv ℝ (transition e e') (e (γ s))) t :=
    (differentiableAt_fderiv_transition he he' (mem_transition_source ht ht')).comp t
      (differentiableAt_chart hγ he ht)
  exact (hD.clm_apply hV).congr_of_eventuallyEq (rep_eventuallyEq hγ.1 he he' ht ht')





namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]
variable (S : LorentzSpacetime E X)







































end LorentzSpacetime

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}



































variable {M}











/-- Jacobi fields only depend on the field on an open set. -/
private theorem IsJacobiField.congr {γ J J' : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : M.IsJacobiField γ J K) (heq : EqOn J J' K) : M.IsJacobiField γ J' K := by
  intro t ht
  have hev : J =ᶠ[𝓝 t] J' := Filter.mem_of_superset (hK.mem_nhds ht) heq
  have hcov : M.covD γ J =ᶠ[𝓝 t] M.covD γ J' := by
    filter_upwards [hev.eventuallyEq_nhds] with s hs
    exact covD_congr hs
  obtain ⟨h1, h2, h3⟩ := h t ht
  refine ⟨h1.congr_of_eventuallyEq hev.symm, h2.congr_of_eventuallyEq hcov.symm, ?_⟩
  rw [← covD_congr hcov, ← hev.self_of_nhds]
  exact h3







variable (M)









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

/-- `covD` depends only on the germs of the curve and of the field. -/
private theorem covD_congr₂ {M : LorentzMetricC2 E} {γ₁ γ₂ V₁ V₂ : ℝ → E} {t : ℝ}
    (hγ : γ₁ =ᶠ[𝓝 t] γ₂) (hV : V₁ =ᶠ[𝓝 t] V₂) : M.covD γ₁ V₁ t = M.covD γ₂ V₂ t := by
  simp only [covD, hγ.deriv_eq, hγ.self_of_nhds, hV.deriv_eq, hV.self_of_nhds]

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

















/-- Fixed-chart regularity can be read in any atlas chart. -/
private theorem alongDiffAt_iff_chart {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    AlongDiffAt γ V t ↔ DifferentiableAt ℝ (rep e γ V) t :=
  ⟨fun h => differentiableAt_rep hγ (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht h,
    fun h => differentiableAt_rep hγ he (chart_mem_atlas E (γ t)) ht (mem_chart_source E (γ t)) h⟩



































































end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem hasDerivAt_prod_fst {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).1) σ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

private theorem hasDerivAt_prod_snd {σ : ℝ → E × E} {σ' : E × E} {t : ℝ} (h : HasDerivAt σ σ' t) :
    HasDerivAt (fun τ => (σ τ).2) σ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := σ t)).comp_hasDerivAt t h

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)





/-- The position of an actual spray solution is an actual geodesic, with velocity its derivative. -/
private theorem isGeodesic_of_spray {σ : ℝ → E × E} {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIn : I.Nonempty) (hmem : ∀ t ∈ I, σ t ∈ M.phaseDom)
    (hσ : ∀ t ∈ I, HasDerivAt σ (M.geodesicField (σ t)) t) :
    M.IsGeodesic (fun t => (σ t).1) I ∧ ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := by
  have hd : ∀ t ∈ I, HasDerivAt (fun τ => (σ τ).1) (σ t).2 t := fun t ht =>
    hasDerivAt_prod_fst (hσ t ht)
  have hderiv : ∀ t ∈ I, deriv (fun τ => (σ τ).1) t = (σ t).2 := fun t ht => (hd t ht).deriv
  refine ⟨⟨hI, hIc, hIn, fun t ht => (hmem t ht).1, fun t ht => by rw [hderiv t ht]; exact hd t ht,
    fun t ht => ?_⟩, hderiv⟩
  have hev : deriv (fun τ => (σ τ).1) =ᶠ[𝓝 t] fun τ => (σ τ).2 :=
    Filter.mem_of_superset (hI.mem_nhds ht) hderiv
  rw [hderiv t ht]
  exact (hasDerivAt_prod_snd (hσ t ht)).congr_of_eventuallyEq hev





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

/-- Chart Jacobi fields only depend on the curve on an open set. -/
private theorem IsJacobiField.congr_curve {M : LorentzMetricC2 E} {c c' J : ℝ → E} {K : Set ℝ}
    (hK : IsOpen K) (h : M.IsJacobiField c J K) (heq : EqOn c c' K) : M.IsJacobiField c' J K := by
  intro t ht
  have hev : ∀ s ∈ K, c =ᶠ[𝓝 s] c' := fun s hs => Filter.mem_of_superset (hK.mem_nhds hs) heq
  have hcov : M.covD c J =ᶠ[𝓝 t] M.covD c' J :=
    Filter.mem_of_superset (hK.mem_nhds ht) fun s hs =>
      covD_congr₂ (hev s hs) (EventuallyEq.refl _ J)
  obtain ⟨h1, h2, h3⟩ := h t ht
  refine ⟨h1, h2.congr_of_eventuallyEq hcov.symm, ?_⟩
  rw [← covD_congr₂ (hev t ht) hcov, ← (hev t ht).self_of_nhds, ← (hev t ht).deriv_eq]
  exact h3

end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable {S : LorentzSpacetimeC2 E X}













private theorem rep_eq_trD_rep {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {γ : ℝ → X} {V : ℝ → E} {t : ℝ} (ht : γ t ∈ e.source)
    (ht' : γ t ∈ e'.source) : rep e' γ V t = trD e e' (γ t) (rep e γ V t) := by
  have hc := chart_mem_atlas E (γ t)
  have := trD_comp hc he he' (mem_chart_source E (γ t)) ht ht'
  simp only [rep]
  rw [← ContinuousLinearMap.comp_apply, this]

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

private theorem isSpacetimeGeodesic_phaseCurve (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    {z : E × E} (hz : z ∈ V) : S.IsSpacetimeGeodesic (phaseCurve e Φ z) (Ioo (t₀ - ε) (t₀ + ε)) := by
  have hε := hΦ.pos
  have hn : (Ioo (t₀ - ε) (t₀ + ε)).Nonempty := ⟨t₀, by constructor <;> linarith⟩
  have hgeo := (S.metric e he).isGeodesic_of_spray isOpen_Ioo isPreconnected_Ioo hn
    (fun t ht => hΦ.mem z hz t ht) (fun t ht => hΦ.ode z hz t ht)
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, hn, fun t ht => ⟨e, he, Ioo (t₀ - ε) (t₀ + ε), ht,
    subset_rfl, fun s hs => (phaseCurve_mem hΦ hz hs).1, ?_⟩⟩
  exact hgeo.1.congr fun s hs => (phaseCurve_mem hΦ hz hs).2.symm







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

variable {S : LorentzSpacetimeC2 E X} {e : OpenPartialHomeomorph X E} {he : e ∈ atlas E X}
  {t₀ ε : ℝ} {V : Set (E × E)} {Φ : ℝ × (E × E) → E × E}

/-- **Actual variations of `X`-valued phase families are SG-20 Jacobi fields.** -/
private theorem __p2m_sourceProof_c5250bbbad3ddeca (hΦ : (S.metric e he).IsC1PhaseFlow t₀ ε V Φ)
    (hY : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      HasFDerivAt (fun q => Φ (t, q)) (initDeriv Φ t z) z)
    (hY0 : ∀ z ∈ V, initDeriv Φ t₀ z = ContinuousLinearMap.id ℝ (E × E))
    (hYd : ∀ z ∈ V, ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ h : E × E,
      HasDerivAt (fun τ => initDeriv Φ τ z h)
        (fderiv ℝ (S.metric e he).geodesicField (Φ (t, z)) (initDeriv Φ t z h)) t)
    {zc : ℝ → E × E} {δ : ℝ} (hδ : 0 < δ) (hzV : ∀ s ∈ Ioo (-δ) δ, zc s ∈ V)
    (hzc : ContDiffOn ℝ 1 zc (Ioo (-δ) δ)) :
    (∀ s ∈ Ioo (-δ) δ,
      S.IsSpacetimeGeodesic (phaseCurve e Φ (zc s)) (Ioo (t₀ - ε) (t₀ + ε))) ∧
    S.IsJacobiAlong (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))
      (Ioo (t₀ - ε) (t₀ + ε)) ∧
    (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε),
      rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t =
        varPos Φ zc t ∧
      rep e (phaseCurve e Φ (zc 0))
          (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t =
        varVel Φ zc t + (S.metric e he).Γ (Φ (t, zc 0)).1 (Φ (t, zc 0)).2 (varPos Φ zc t)) ∧
    rep e (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
      (deriv zc 0).1 ∧
    rep e (phaseCurve e Φ (zc 0))
        (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
      (deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 ∧
    ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
      phaseCurve e Φ (zc 0) t₀ ∈ e'.source →
      rep e' (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s)) t₀ =
        trD e e' (phaseCurve e Φ (zc 0) t₀) (deriv zc 0).1 ∧
      rep e' (phaseCurve e Φ (zc 0))
          (S.covDA (phaseCurve e Φ (zc 0)) (varField fun s => phaseCurve e Φ (zc s))) t₀ =
        trD e e' (phaseCurve e Φ (zc 0) t₀)
          ((deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1) := by
  set I := Ioo (t₀ - ε) (t₀ + ε)
  have hε := hΦ.pos
  have ht₀ : t₀ ∈ I := ⟨by linarith, by linarith⟩
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hz0 : zc 0 ∈ V := hzV 0 h0δ
  obtain ⟨-, -, hpt, hjacC, hW0, hcov0⟩ :=
    LorentzMetricC2.variation_of_flow hΦ hY hY0 hYd hδ hzV hzc
  set γ := phaseCurve e Φ (zc 0)
  set F : ℝ → ℝ → X := fun s => phaseCurve e Φ (zc s)
  set J := varField (E := E) F
  have hγ : S.IsSpacetimeGeodesic γ I := isSpacetimeGeodesic_phaseCurve hΦ hz0
  have hγe : ∀ t ∈ I, γ t ∈ e.source ∧ e (γ t) = (Φ (t, zc 0)).1 := fun t ht =>
    phaseCurve_mem hΦ hz0 ht
  have hzd : HasDerivAt zc (deriv zc 0) 0 :=
    ((hzc.differentiableOn one_ne_zero) 0 h0δ).differentiableAt
      (isOpen_Ioo.mem_nhds h0δ) |>.hasDerivAt
  have hsd : ∀ t ∈ I, HasDerivAt (fun s => (Φ (t, zc s)).1) (varPos Φ zc t) 0 := by
    intro t ht
    have h := hasDerivAt_prod_fst ((hY (zc 0) hz0 t ht).comp_hasDerivAt (0 : ℝ) hzd)
    have e1 : (initDeriv Φ t (zc 0) (deriv zc 0)).1 = varPos Φ zc t := by
      rw [← (hpt t ht).1]
    rw [e1] at h
    exact h
  have hJ : ∀ t ∈ I, J t = trD e (chartAt E (γ t)) (γ t) (varPos Φ zc t) := by
    intro t ht
    have hc := chart_mem_atlas E (γ t)
    have hy : (Φ (t, zc 0)).1 ∈ (transition e (chartAt E (γ t))).source := by
      rw [← (hγe t ht).2]; exact mem_transition_source (hγe t ht).1 (mem_chart_source E _)
    have hd := (hasFDerivAt_transition he hc hy).comp_hasDerivAt (0 : ℝ) (hsd t ht)
    have hfun : (fun s => chartAt E (F 0 t) (F s t)) =
        (transition e (chartAt E (γ t))) ∘ fun s => (Φ (t, zc s)).1 := rfl
    simp only [J, varField, vel]
    rw [hfun, hd.deriv]
    simp only [trD, (hγe t ht).2]
  have hrep : ∀ t ∈ I, rep e γ J t = varPos Φ zc t := by
    intro t ht
    simp only [rep]
    rw [hJ t ht]
    exact trD_inv he (chart_mem_atlas E (γ t)) (hγe t ht).1 (mem_chart_source E (γ t)) _
  have hjacE : (S.metric e he).IsJacobiField (fun s => e (γ s)) (rep e γ J) I :=
    (hjacC.congr isOpen_Ioo fun t ht => (hrep t ht).symm).congr_curve isOpen_Ioo
      fun t ht => (hγe t ht).2.symm
  have hjac : S.IsJacobiAlong γ J I :=
    (S.isJacobiAlong_iff_chart hγ isOpen_Ioo subset_rfl he fun s hs => (hγe s hs).1).2 hjacE
  have hcovrep : ∀ t ∈ I, rep e γ (S.covDA γ J) t =
      (S.metric e he).covD (fun τ => (Φ (τ, zc 0)).1) (varPos Φ zc) t := by
    intro t ht
    have hcd := hγ.curveDiffAt S ht
    have hrepev : rep e γ J =ᶠ[𝓝 t] varPos Φ zc :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) hrep
    have hcurv : (fun s => e (γ s)) =ᶠ[𝓝 t] fun s => (Φ (s, zc 0)).1 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => (hγe s hs).2
    have hdiff : DifferentiableAt ℝ (rep e γ J) t :=
      (hpt t ht).2.1.differentiableAt.congr_of_eventuallyEq hrepev
    have hal : AlongDiffAt γ J t := (alongDiffAt_iff_chart hcd he (hγe t ht).1).2 hdiff
    rw [S.rep_covDA hcd hal he (hγe t ht).1, LorentzMetricC2.covD_congr₂ hcurv hrepev]
  have hrep0 : rep e γ J t₀ = (deriv zc 0).1 := by rw [hrep t₀ ht₀, hW0]
  have hcov0' : rep e γ (S.covDA γ J) t₀ =
      (deriv zc 0).2 + (S.metric e he).Γ (zc 0).1 (zc 0).2 (deriv zc 0).1 := by
    rw [hcovrep t₀ ht₀, hcov0]
  refine ⟨fun s hs => isSpacetimeGeodesic_phaseCurve hΦ (hzV s hs), hjac,
    fun t ht => ⟨hrep t ht, by rw [hcovrep t ht]; exact (hpt t ht).2.2.2⟩, hrep0, hcov0',
    fun e' he' hs' => ⟨?_, ?_⟩⟩
  · rw [rep_eq_trD_rep he he' (hγe t₀ ht₀).1 hs', hrep0]
  · rw [rep_eq_trD_rep he he' (hγe t₀ ht₀).1 hs', hcov0']

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_c5250bbbad3ddeca) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_c5250bbbad3ddeca

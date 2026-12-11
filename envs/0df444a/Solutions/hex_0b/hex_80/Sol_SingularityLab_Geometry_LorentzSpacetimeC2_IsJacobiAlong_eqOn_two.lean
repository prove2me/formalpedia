-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.eqOn_two
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:05:52.279958+00:00
-- url     : https://prove2.me/submissions/60320e81-422f-4f56-bf51-99911a0ae945

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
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
import Theorems.hex_21.hex_08.Thm_SingularityLab_Geometry_LorentzMetricC2_continuousAt_jacobiSys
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
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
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























private theorem pref_rep {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X} {V : ℝ → E}
    {t : ℝ} (ht : γ t ∈ e.source) : pref e γ (rep e γ V) t = V t :=
  trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)

private theorem rep_chartAt {γ : ℝ → X} {V : ℝ → E} {t : ℝ} :
    rep (chartAt E (γ t)) γ V t = V t := by
  simp [rep, trD_self (mem_chart_source E (γ t))]



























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

open ContinuousLinearMap Filter Topology Set Manifold



section Glue





variable {α β : Type*}



end Glue



private theorem linear_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {t₀ : ℝ} (hA : ContinuousAt A t₀) {α β : ℝ → F}
    (hα : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (A t (α t)) t)
    (hβ : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (A t (β t)) t) (h0 : α t₀ = β t₀) : α =ᶠ[𝓝 t₀] β := by
  have hb : ∀ᶠ t in 𝓝 t₀, ‖A t‖₊ ≤ ‖A t₀‖₊ + 1 := by
    exact (hA.nnnorm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun t ht => ht.le
  refine ODE_solution_unique_of_eventually (v := fun t x => A t x) (s := fun _ => univ)
    (K := ‖A t₀‖₊ + 1) (hb.mono fun t ht => ((A t).lipschitz.weaken ht).lipschitzOnWith)
    (hα.mono fun t ht => ⟨ht, mem_univ _⟩) (hβ.mono fun t ht => ⟨ht, mem_univ _⟩) h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}













end LorentzMetric

end SingularityLab.Geometry

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable {M : LorentzMetric E}



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

private theorem rep_congr {e : OpenPartialHomeomorph X E} {γ : ℝ → X} {V W : ℝ → E} {t : ℝ}
    (h : V =ᶠ[𝓝 t] W) : rep e γ V =ᶠ[𝓝 t] rep e γ W :=
  h.mono fun s hs => by simp only [rep, hs]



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





/-- A Jacobi field solves the first-order system with `P = covD J`. -/
private theorem IsJacobiField.hasDerivAt_sys {γ J : ℝ → E} {K : Set ℝ} (hJ : M.IsJacobiField γ J K)
    {t : ℝ} (ht : t ∈ K) :
    HasDerivAt J (M.covD γ J t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt (M.covD γ J) (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) -
        M.Γ (γ t) (deriv γ t) (M.covD γ J t)) t := by
  obtain ⟨d1, d2, heq⟩ := hJ t ht
  have e1 : deriv J t = M.covD γ J t - M.Γ (γ t) (deriv γ t) (J t) := by simp [covD]
  have e2 : deriv (M.covD γ J) t =
      -M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (M.covD γ J t) := by
    have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
        M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
    rw [eq_neg_of_add_eq_zero_left heq] at this
    linear_combination (norm := module) -this
  exact ⟨e1 ▸ d1.hasDerivAt, e2 ▸ d2.hasDerivAt⟩



/-- **Local uniqueness of chart Jacobi fields** from `(J, D_tJ)` at one point. -/
private theorem IsJacobiField.eventuallyEq {γ J₁ J₂ : ℝ → E} {I K : Set ℝ} (hγ : M.IsGeodesic γ I)
    (hK : IsOpen K) (hKI : K ⊆ I) (h₁ : M.IsJacobiField γ J₁ K) (h₂ : M.IsJacobiField γ J₂ K)
    {t₀ : ℝ} (ht₀ : t₀ ∈ K) (hJ : J₁ t₀ = J₂ t₀) (hP : M.covD γ J₁ t₀ = M.covD γ J₂ t₀) :
    J₁ =ᶠ[𝓝 t₀] J₂ := by
  have hsys : ∀ {J : ℝ → E}, M.IsJacobiField γ J K → ∀ t ∈ K,
      HasDerivAt (fun s => (J s, M.covD γ J s)) (M.jacobiSys γ t (J t, M.covD γ J t)) t := by
    intro J hJ t ht
    have h := hJ.hasDerivAt_sys ht
    exact h.1.prodMk h.2
  have ev : ∀ᶠ t in 𝓝 t₀, t ∈ K := hK.mem_nhds ht₀
  have hq := linear_eventuallyEq (continuousAt_jacobiSys hγ (hKI ht₀))
    (ev.mono fun t ht => hsys h₁ t ht) (ev.mono fun t ht => hsys h₂ t ht)
    (by rw [hJ, hP])
  exact hq.mono fun t ht => congrArg Prod.fst ht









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



end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

























private theorem covDA_congr {γ : ℝ → X} {V W : ℝ → E} {t : ℝ} (h : V =ᶠ[𝓝 t] W) :
    S.covDA γ V t = S.covDA γ W t :=
  LorentzMetricC2.covD_congr (rep_congr h)















































/-- **Uniqueness of Jacobi fields** along a space-time geodesic from `(J, D_tJ)` at one point, on
any connected open subinterval; `J` and `D_tJ` agree there. -/
private theorem IsJacobiAlong.__p2m_sourceProof_9dc4f69c666b297e {γ : ℝ → X} {I : Set ℝ} (hγ : S.IsSpacetimeGeodesic γ I)
    {K : Set ℝ} (hKo : IsOpen K) (hKc : IsPreconnected K) (hKI : K ⊆ I) {J₁ J₂ : ℝ → E}
    (h₁ : S.IsJacobiAlong γ J₁ K) (h₂ : S.IsJacobiAlong γ J₂ K) {s : ℝ} (hs : s ∈ K)
    (hJ : J₁ s = J₂ s) (hP : S.covDA γ J₁ s = S.covDA γ J₂ s) :
    K ⊆ {r | J₁ r = J₂ r ∧ S.covDA γ J₁ r = S.covDA γ J₂ r} := by
  refine subset_of_open_closed hKc ?_ ?_ hs ⟨hJ, hP⟩
  · rintro r hr ⟨hJr, hPr⟩
    have hc := chart_mem_atlas E (γ r)
    have hrc := mem_chart_source E (γ r)
    obtain ⟨ε, hε, hsub, hse⟩ := exists_Ioo_chart hKo hr (hγ.continuousAt S (hKI hr)) hrc
    have hrL : r ∈ Ioo (r - ε) (r + ε) := ⟨by linarith, by linarith⟩
    have hg := hγ.chart_Ioo S hc hε (hsub.trans hKI) hse
    have hL := fun {J} (hJ : S.IsJacobiAlong γ J K) =>
      (S.isJacobiAlong_iff_chart hγ isOpen_Ioo (hsub.trans hKI) hc hse (J := J)).1
        fun r' hr' => hJ r' (hsub hr')
    have hcov : ∀ {J}, S.IsJacobiAlong γ J K →
        (S.metric _ hc).covD (fun s => chartAt E (γ r) (γ s)) (rep (chartAt E (γ r)) γ J) r =
          S.covDA γ J r := fun {J} hJ => by
      rw [← S.rep_covDA (hγ.curveDiffAt S (hKI hr)) (hJ r hr).1.1 hc hrc, rep_chartAt]
    have heq := LorentzMetricC2.IsJacobiField.eventuallyEq hg isOpen_Ioo subset_rfl (hL h₁)
      (hL h₂) hrL (by simp only [rep, hJr]) (by rw [hcov h₁, hcov h₂, hPr])
    have hJJ : J₁ =ᶠ[𝓝 r] J₂ := by
      filter_upwards [heq, isOpen_Ioo.mem_nhds hrL] with r' h' hr'
      rw [← pref_rep hc (hse r' hr') (V := J₁), ← pref_rep hc (hse r' hr') (V := J₂)]
      simp only [pref, h']
    filter_upwards [hJJ.eventuallyEq_nhds] with r' h'
    exact ⟨h'.self_of_nhds, S.covDA_congr h'⟩
  · intro r hr hfreq
    have hrc := mem_chart_source E (γ r)
    have e1 := tendsto_nhds_unique_of_frequently_eq (h₁ r hr).1.1.continuousAt
      (h₂ r hr).1.1.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [hr'.1])
    have e2 := tendsto_nhds_unique_of_frequently_eq (h₁ r hr).1.2.continuousAt
      (h₂ r hr).1.2.continuousAt
      (hfreq.mono fun r' hr' => by simp only [rep]; rw [hr'.2])
    simp only [rep, trD_self hrc, ContinuousLinearMap.id_apply] at e1 e2
    exact ⟨e1, e2⟩











end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.__p2m_sourceProof_9dc4f69c666b297e) := @SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong.__p2m_sourceProof_9dc4f69c666b297e

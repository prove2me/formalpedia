-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzMetricC2.exists_jacobi
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:31:31.941224+00:00
-- url     : https://prove2.me/submissions/578fc785-1e7d-471c-96d7-e2b2cb90507b

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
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
import Theorems.hex_66.hex_6b.Thm_SingularityLab_Analysis_exists_forward
import Theorems.hex_3c.hex_cb.Thm_SingularityLab_Analysis_hasDerivWithinAt_glue
import Theorems.hex_21.hex_08.Thm_SingularityLab_Geometry_LorentzMetricC2_continuousAt_jacobiSys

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




namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]



variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}





/-- Backward existence from `t₀` to `a` (time reflection of `exists_forward`). -/
private theorem exists_backward (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc a t₀, HasDerivWithinAt α (A t (α t)) (Icc a t₀) t := by
  have hA' : ContinuousOn (fun s => -A (-s)) (Icc (-b) (-a)) := by
    refine (hA.comp continuousOn_neg fun s hs => ?_).neg
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨α, hα0, hα⟩ :=
    exists_forward hA' (t₀ := -t₀) ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩ x₀
  refine ⟨fun t => α (-t), by simpa using hα0, fun t ht => ?_⟩
  have hmaps : MapsTo (fun s : ℝ => -s) (Icc a t₀) (Icc (-t₀) (-a)) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h1 := (hα (-t) (hmaps ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hmaps
  simpa [Function.comp_def] using h1

/-- **Linear ODE existence on `[a,b]`** with initial time anywhere in `[a,b]`. -/
private theorem exists_linearODE_Icc (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt α (A t (α t)) (Icc a b) t := by
  obtain ⟨α₁, h₁0, h₁⟩ := exists_backward hA ht₀ x₀
  obtain ⟨α₂, h₂0, h₂⟩ := exists_forward hA ht₀ x₀
  refine ⟨fun s => if s ≤ t₀ then α₁ s else α₂ s, by simp [h₁0], ?_⟩
  exact hasDerivWithinAt_glue ht₀.1 ht₀.2 h₁ h₂ (h₁0.trans h₂0.symm)

/-- **Linear ODE existence, two-sided derivatives.**  If `A` is continuous on an open,
order-connected `I ⊇ [c,d]`, then for `t₀ ∈ [c,d]` there is a solution with genuine
derivatives at every point of `[c,d]`. -/
private theorem exists_linearODE {I : Set ℝ} (hI : IsOpen I) (hIc : I.OrdConnected)
    (hA : ContinuousOn A I) {c d t₀ : ℝ} (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d)
    (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧ ∀ t ∈ Icc c d, HasDerivAt α (A t (α t)) t := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hI c hc
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hI d hd
  have ha : c - ε₁ / 2 ∈ I := h₁ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hb : d + ε₂ / 2 ∈ I := h₂ (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
  have hsub : Icc (c - ε₁ / 2) (d + ε₂ / 2) ⊆ I := hIc.out ha hb
  obtain ⟨α, hα0, hα⟩ := exists_linearODE_Icc (hA.mono hsub)
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ x₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  have htI : t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (hα t htI).hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))

end SingularityLab.Analysis

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

































private theorem jacobiSys_apply (γ : ℝ → E) (t : ℝ) (q : E × E) :
    M.jacobiSys γ t q = (q.2 - M.Γ (γ t) (deriv γ t) q.1,
      -M.riem (γ t) q.1 (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) q.2) := rfl

variable {M}







/-- A solution `(J, P)` of the first-order system on an open set: `covD J = P` and `J` is a Jacobi
field. -/
private theorem isJacobiField_of_sys {γ J P : ℝ → E} {K : Set ℝ} (hK : IsOpen K)
    (h : ∀ t ∈ K, HasDerivAt J (P t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt P (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (P t)) t) :
    (∀ t ∈ K, M.covD γ J t = P t) ∧ M.IsJacobiField γ J K := by
  have hcov : ∀ t ∈ K, M.covD γ J t = P t := fun t ht => by
    simp only [covD, (h t ht).1.deriv]; abel
  refine ⟨hcov, fun t ht => ?_⟩
  have hev : M.covD γ J =ᶠ[𝓝 t] P := Filter.mem_of_superset (hK.mem_nhds ht) hcov
  refine ⟨(h t ht).1.differentiableAt, ((h t ht).2.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  have : M.covD γ (M.covD γ J) t = deriv (M.covD γ J) t +
      M.Γ (γ t) (deriv γ t) (M.covD γ J t) := rfl
  rw [this, hev.deriv_eq, (h t ht).2.deriv, hev.self_of_nhds]
  abel





private theorem IsJacobiField.mono {γ J : ℝ → E} {K K' : Set ℝ} (h : M.IsJacobiField γ J K)
    (hK : K' ⊆ K) : M.IsJacobiField γ J K' := fun t ht => h t (hK ht)





variable (M)





/-- **Jacobi existence** (chart level) with prescribed `J(t₀)`, `D_tJ(t₀)` on a compact
subinterval, from the true first-order system. -/
private theorem __p2m_sourceProof_5e60017aa6e99196 {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {c d t₀ : ℝ}
    (hc : c ∈ I) (hd : d ∈ I) (ht₀ : t₀ ∈ Icc c d) (j p : E) :
    ∃ J : ℝ → E, J t₀ = j ∧ M.covD γ J t₀ = p ∧ M.IsJacobiField γ J (Icc c d) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 h.isOpen c hc
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 h.isOpen d hd
  have hc' : c - ε₁ / 2 ∈ I := h₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hd' : d + ε₂ / 2 ∈ I := h₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hAc : ContinuousOn (M.jacobiSys γ) I := fun t ht =>
    (continuousAt_jacobiSys h ht).continuousWithinAt
  obtain ⟨α, hα0, hα⟩ := Analysis.exists_linearODE h.isOpen
    (isPreconnected_iff_ordConnected.1 h.isPreconnected) hAc hc' hd'
    (t₀ := t₀) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ (j, p)
  set J : ℝ → E := fun t => (α t).1
  set P : ℝ → E := fun t => (α t).2
  set L : Set ℝ := Ioo (c - ε₁ / 2) (d + ε₂ / 2)
  have hsys : ∀ t ∈ L, HasDerivAt J (P t - M.Γ (γ t) (deriv γ t) (J t)) t ∧
      HasDerivAt P (-M.riem (γ t) (J t) (deriv γ t) (deriv γ t) - M.Γ (γ t) (deriv γ t) (P t)) t := by
    intro t ht
    have ht' : t ∈ Icc (c - ε₁ / 2) (d + ε₂ / 2) := Ioo_subset_Icc_self ht
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht')
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht')
    rw [jacobiSys_apply] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hcov, hJac⟩ := isJacobiField_of_sys isOpen_Ioo hsys
  have ht₀L : t₀ ∈ L := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  refine ⟨J, by simp [J, hα0], by rw [hcov t₀ ht₀L]; simp [P, hα0], hJac.mono fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩



end LorentzMetricC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_5e60017aa6e99196) := @SingularityLab.Geometry.LorentzMetricC2.__p2m_sourceProof_5e60017aa6e99196

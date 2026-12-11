-- Prove2me | Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
-- name    : SingularityLab_C2ProofContext_Geometry_Curve
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T09:19:53.450738+00:00
-- url     : https://prove2.me/theorems/c98a19de-e008-509b-863e-3c7bfda4f040
-- title:
--   Singularity Theorems II: Curve construction context
-- statement:
--   This supplementary bundle retains the actual source definitions and the genuinely proved construction helpers from `SingularityLab.Geometry.Curve`. It extends the already published definition context of Singularity Theorems II, preserving every source hypothesis, binder scope, domain and normalization in the accompanying Lean declarations. Construction helpers have their real proofs here; no theorem stub or global causal-core assumption is used. The nine mission headline proofs remain separate theorem nodes.
--
--   The retained source declaration catalogue is: `SingularityLab.Geometry.LorentzMetric.IsGeodesic`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.casesOn`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.eqOn`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.eventuallyEq`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.hasDerivAt`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.hasDerivAt_deriv`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.hasDerivAt_prod`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.isOpen`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.isPreconnected`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.mem_U`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.mk`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.nonempty`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.rec`, `SingularityLab.Geometry.LorentzMetric.IsGeodesic.recOn`, `SingularityLab.Geometry.LorentzMetric.IsMaximalGeodesic`, `SingularityLab.Geometry.LorentzMetric.contDiffAt_geodesicField`, `SingularityLab.Geometry.LorentzMetric.exists_geodesic`, `SingularityLab.Geometry.LorentzMetric.exists_maximal_geodesic`, `SingularityLab.Geometry.LorentzMetric.geodesicField`.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Curve.lean, retained whole commands within lines 65–268. Intended publication-snapshot source link: https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Curve.lean#L65-L268. The GitHub mirror push is a separate publication operation.

import Mathlib
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric

variable (M : LorentzMetric E)







/-- **Geodesic** on a nonempty open connected parameter interval `I`. -/
structure IsGeodesic (γ : ℝ → E) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  nonempty : I.Nonempty
  mem_U : ∀ t ∈ I, γ t ∈ M.U
  hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t
  hasDerivAt_deriv : ∀ t ∈ I, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t

variable {M}





variable (M)

/-- The first-order geodesic vector field on `E × E`: `(x, p) ↦ (p, −Γ x p p)`. -/
noncomputable def geodesicField (q : E × E) : E × E := (q.2, -M.Γ q.1 q.2 q.2)

theorem contDiffAt_geodesicField {q : E × E} (hq : q.1 ∈ M.U) :
    ContDiffAt ℝ 1 M.geodesicField q := by
  have hΓ : ContDiffAt ℝ 1 (fun q : E × E => M.Γ q.1) q :=
    ((M.contDiffAt_Γ hq).of_le (by exact_mod_cast le_top)).comp q contDiffAt_fst
  exact contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg

variable {M}

/-- A geodesic gives an integral curve of `geodesicField`. -/
theorem IsGeodesic.hasDerivAt_prod {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s => (γ s, deriv γ s)) (M.geodesicField (γ t, deriv γ t)) t :=
  (h.hasDerivAt t ht).prodMk (h.hasDerivAt_deriv t ht)

/-- **Local uniqueness** at a point where the data agree. -/
theorem IsGeodesic.eventuallyEq {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ} (h₁ : M.IsGeodesic γ₁ I₁)
    (h₂ : M.IsGeodesic γ₂ I₂) {t₀ : ℝ} (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂)
    (heq : (γ₁ t₀, deriv γ₁ t₀) = (γ₂ t₀, deriv γ₂ t₀)) :
    (fun s => (γ₁ s, deriv γ₁ s)) =ᶠ[𝓝 t₀] (fun s => (γ₂ s, deriv γ₂ s)) := by
  obtain ⟨K, s, hs, hK⟩ := (M.contDiffAt_geodesicField (q := (γ₁ t₀, deriv γ₁ t₀))
    (h₁.mem_U t₀ ht₁)).exists_lipschitzOnWith
  have hc₁ : ContinuousAt (fun s => (γ₁ s, deriv γ₁ s)) t₀ :=
    (h₁.hasDerivAt_prod ht₁).continuousAt
  have hc₂ : ContinuousAt (fun s => (γ₂ s, deriv γ₂ s)) t₀ :=
    (h₂.hasDerivAt_prod ht₂).continuousAt
  have hs₂ : s ∈ 𝓝 (γ₂ t₀, deriv γ₂ t₀) := by rw [← heq]; exact hs
  apply ODE_solution_unique_of_eventually (v := fun _ => M.geodesicField) (s := fun _ => s)
    (K := K) (Eventually.of_forall fun _ => hK)
  · filter_upwards [h₁.isOpen.mem_nhds ht₁, hc₁.preimage_mem_nhds hs] with r hr hrs
    exact ⟨h₁.hasDerivAt_prod hr, hrs⟩
  · filter_upwards [h₂.isOpen.mem_nhds ht₂, hc₂.preimage_mem_nhds hs₂] with r hr hrs
    exact ⟨h₂.hasDerivAt_prod hr, hrs⟩
  · exact heq

/-- **Uniqueness of geodesics** on the whole common parameter interval. -/
theorem IsGeodesic.eqOn {γ₁ γ₂ : ℝ → E} {I₁ I₂ : Set ℝ} (h₁ : M.IsGeodesic γ₁ I₁)
    (h₂ : M.IsGeodesic γ₂ I₂) {t₀ : ℝ} (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂)
    (hx : γ₁ t₀ = γ₂ t₀) (hv : deriv γ₁ t₀ = deriv γ₂ t₀) :
    EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ EqOn (deriv γ₁) (deriv γ₂) (I₁ ∩ I₂) := by
  set Φ₁ := fun s => (γ₁ s, deriv γ₁ s)
  set Φ₂ := fun s => (γ₂ s, deriv γ₂ s)
  set P := I₁ ∩ I₂
  have hPo : IsOpen P := h₁.isOpen.inter h₂.isOpen
  have hPc : IsPreconnected P := by
    rw [isPreconnected_iff_ordConnected] at *
    exact (isPreconnected_iff_ordConnected.1 h₁.isPreconnected).inter
      (isPreconnected_iff_ordConnected.1 h₂.isPreconnected)
  set u := {t | ∀ᶠ s in 𝓝 t, Φ₁ s = Φ₂ s}
  have hcont : ContinuousOn (fun s => Φ₁ s - Φ₂ s) P := fun t ht =>
    ((h₁.hasDerivAt_prod ht.1).continuousAt.sub
      (h₂.hasDerivAt_prod ht.2).continuousAt).continuousWithinAt
  set v := P ∩ (fun s => Φ₁ s - Φ₂ s) ⁻¹' {0}ᶜ
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hv' : IsOpen v := hcont.isOpen_inter_preimage hPo isOpen_compl_singleton
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    intro t htu htv
    exact htv.2 (by simp [htu.self_of_nhds])
  have hcover : P ⊆ u ∪ v := by
    intro t ht
    by_cases h : Φ₁ t = Φ₂ t
    · exact Or.inl (h₁.eventuallyEq h₂ ht.1 ht.2 h)
    · exact Or.inr ⟨ht, by simpa [sub_eq_zero] using h⟩
  have hne : (P ∩ u).Nonempty :=
    ⟨t₀, ⟨ht₁, ht₂⟩, h₁.eventuallyEq h₂ ht₁ ht₂ (by simp [hx, hv])⟩
  have hsub := hPc.subset_left_of_subset_union hu hv' hdisj hcover hne
  have hall : ∀ t ∈ P, Φ₁ t = Φ₂ t := fun t ht => (hsub ht).self_of_nhds
  exact ⟨fun t ht => congrArg Prod.fst (hall t ht), fun t ht => congrArg Prod.snd (hall t ht)⟩

/-- **Local existence of geodesics** with arbitrary initial point in `U` and velocity. -/
theorem exists_geodesic {x₀ : E} (hx : x₀ ∈ M.U) (v₀ : E) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → E, γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧
      M.IsGeodesic γ (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (M.contDiffAt_geodesicField (q := (x₀, v₀)) hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      t₀
  set γ : ℝ → E := fun t => (α t).1
  have hγd : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt γ (α t).2 t := fun t ht => by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t ht)
    exact h
  have hderiv : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv γ t = (α t).2 := fun t ht => (hγd t ht).deriv
  have hderiv_ev : ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), deriv γ =ᶠ[𝓝 t] fun s => (α s).2 :=
    fun t ht => Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => hderiv s hs
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  -- shrink so that the curve stays in `U`
  have hcont : ContinuousAt γ t₀ := (hγd t₀ ht₀).continuousAt
  have hU : γ ⁻¹' M.U ∈ 𝓝 t₀ := hcont.preimage_mem_nhds (M.isOpen_U.mem_nhds (by simp [γ, hα0, hx]))
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  set ε' := min ε δ
  have hε' : 0 < ε' := lt_min hε hδ
  have hsub : Ioo (t₀ - ε') (t₀ + ε') ⊆ Ioo (t₀ - ε) (t₀ + ε) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε δ]) (by linarith [min_le_left ε δ])
  refine ⟨ε', hε', γ, by simp [γ, hα0], by rw [hderiv t₀ ht₀, hα0], ?_⟩
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, ⟨t₀, by constructor <;> linarith⟩, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · apply hδU
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_right ε δ]
  · rw [hderiv t (hsub ht)]; exact hγd t (hsub ht)
  · have h2 : HasDerivAt (fun s => (α s).2) (-M.Γ (α t).1 (α t).2 (α t).2) t := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t (hα t (hsub ht))
      exact h
    rw [hderiv t (hsub ht)]
    exact h2.congr_of_eventuallyEq (hderiv_ev t (hsub ht))

/-- **Maximal geodesic** (relative to the coordinate domain `U`): no geodesic on a larger
interval extends it with the same affine parameter. -/
def IsMaximalGeodesic (M : LorentzMetric E) (γ : ℝ → E) (I : Set ℝ) : Prop :=
  M.IsGeodesic γ I ∧ ∀ (γ' : ℝ → E) (J : Set ℝ), M.IsGeodesic γ' J → I ⊆ J → EqOn γ γ' I → J ⊆ I

/-- **Existence of the maximal extension.**  Given initial data `(x₀, v₀)` at `t₀`, there is a
geodesic `γ` on `I ∋ t₀` with this data which is maximal, and every geodesic with the same
data at `t₀` is a restriction of `γ`. -/
theorem exists_maximal_geodesic {x₀ : E} (hx : x₀ ∈ M.U) (v₀ : E) (t₀ : ℝ) :
    ∃ (γ : ℝ → E) (I : Set ℝ), t₀ ∈ I ∧ γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧
      M.IsMaximalGeodesic γ I ∧
      ∀ (γ' : ℝ → E) (J : Set ℝ), M.IsGeodesic γ' J → t₀ ∈ J → γ' t₀ = x₀ →
        deriv γ' t₀ = v₀ → J ⊆ I ∧ EqOn γ' γ J := by
  classical
  -- admissible pairs
  let Good : (ℝ → E) × Set ℝ → Prop := fun p =>
    M.IsGeodesic p.1 p.2 ∧ t₀ ∈ p.2 ∧ p.1 t₀ = x₀ ∧ deriv p.1 t₀ = v₀
  have agree : ∀ p q, Good p → Good q → EqOn p.1 q.1 (p.2 ∩ q.2) := fun p q hp hq =>
    (hp.1.eqOn hq.1 hp.2.1 hq.2.1 (hp.2.2.1.trans hq.2.2.1.symm)
      (hp.2.2.2.trans hq.2.2.2.symm)).1
  set I : Set ℝ := ⋃₀ {J | ∃ γ', Good (γ', J)}
  have memI : ∀ t, t ∈ I ↔ ∃ p, Good p ∧ t ∈ p.2 := by
    intro t
    simp only [I, mem_sUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨J, ⟨γ', hg⟩, ht⟩; exact ⟨(γ', J), hg, ht⟩
    · rintro ⟨p, hp, ht⟩; exact ⟨p.2, ⟨p.1, hp⟩, ht⟩
  let γ : ℝ → E := fun t => if h : ∃ p, Good p ∧ t ∈ p.2 then h.choose.1 t else x₀
  have γ_eq : ∀ p, Good p → EqOn γ p.1 p.2 := by
    intro p hp t ht
    have h : ∃ p, Good p ∧ t ∈ p.2 := ⟨p, hp, ht⟩
    simp only [γ, dif_pos h]
    exact agree _ _ h.choose_spec.1 hp ⟨h.choose_spec.2, ht⟩
  have γ_ev : ∀ p, Good p → ∀ t ∈ p.2, γ =ᶠ[𝓝 t] p.1 := fun p hp t ht =>
    Filter.mem_of_superset (hp.1.isOpen.mem_nhds ht) (γ_eq p hp)
  -- a local geodesic exists
  obtain ⟨ε, hε, γ₀, hγ₀x, hγ₀v, hγ₀⟩ := M.exists_geodesic hx v₀ t₀
  have hgood₀ : Good (γ₀, Ioo (t₀ - ε) (t₀ + ε)) :=
    ⟨hγ₀, ⟨by linarith, by linarith⟩, hγ₀x, hγ₀v⟩
  have ht₀I : t₀ ∈ I := (memI t₀).2 ⟨_, hgood₀, hgood₀.2.1⟩
  have hgeo : M.IsGeodesic γ I := by
    refine ⟨?_, ?_, ⟨t₀, ht₀I⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact isOpen_sUnion fun J ⟨γ', hg⟩ => hg.1.isOpen
    · exact isPreconnected_sUnion t₀ _ (fun J ⟨γ', hg⟩ => hg.2.1)
        (fun J ⟨γ', hg⟩ => hg.1.isPreconnected)
    · obtain ⟨p, hp, htp⟩ := (memI t).1 ht
      rw [γ_eq p hp htp]; exact hp.1.mem_U t htp
    · obtain ⟨p, hp, htp⟩ := (memI t).1 ht
      rw [(γ_ev p hp t htp).deriv_eq]
      exact (hp.1.hasDerivAt t htp).congr_of_eventuallyEq (γ_ev p hp t htp)
    · obtain ⟨p, hp, htp⟩ := (memI t).1 ht
      have hd : deriv γ =ᶠ[𝓝 t] deriv p.1 :=
        Filter.mem_of_superset (hp.1.isOpen.mem_nhds htp) fun s hs => (γ_ev p hp s hs).deriv_eq
      rw [hd.self_of_nhds, γ_eq p hp htp]
      exact (hp.1.hasDerivAt_deriv t htp).congr_of_eventuallyEq hd
  have hγx : γ t₀ = x₀ := by rw [γ_eq _ hgood₀ hgood₀.2.1]; exact hγ₀x
  have hγv : deriv γ t₀ = v₀ := by
    rw [(γ_ev _ hgood₀ t₀ hgood₀.2.1).deriv_eq]; exact hγ₀v
  refine ⟨γ, I, ht₀I, hγx, hγv, ⟨hgeo, fun γ' J hJ hIJ hEq => ?_⟩, fun γ' J hJ ht hx' hv' => ?_⟩
  · have hv'' : deriv γ' t₀ = v₀ := by
      have hev : γ =ᶠ[𝓝 t₀] γ' := Filter.mem_of_superset (hgeo.isOpen.mem_nhds ht₀I) hEq
      rw [← hev.deriv_eq, hγv]
    have hgood : Good (γ', J) := ⟨hJ, hIJ ht₀I, (hEq ht₀I).symm.trans hγx, hv''⟩
    intro t ht
    exact (memI t).2 ⟨_, hgood, ht⟩
  · have hgood : Good (γ', J) := ⟨hJ, ht, hx', hv'⟩
    refine ⟨fun t htJ => (memI t).2 ⟨_, hgood, htJ⟩, fun t htJ => (γ_eq _ hgood htJ).symm⟩



variable (M)





end LorentzMetric

end SingularityLab.Geometry



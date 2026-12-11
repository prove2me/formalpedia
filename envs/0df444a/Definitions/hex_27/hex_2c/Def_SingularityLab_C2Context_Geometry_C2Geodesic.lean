-- Prove2me | Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
-- name    : SingularityLab_C2Context_Geometry_C2Geodesic
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:07:28.836659+00:00
-- url     : https://prove2.me/theorems/272c46f6-18be-5368-b313-97dd2b89503e
-- title:
--   Local existence and uniqueness for C² coordinate geodesics
-- statement:
--   The retained proved results establish local solutions of the actual coordinate geodesic equation, with its differentiability and domain conditions. Equality of solutions propagates on the specified common connected parameter set under the stated shared initial position and velocity hypotheses.
--
--   These proofs are needed to construct and identify the maximal geodesics appearing in the retained definitions.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Geodesic.lean, retained declarations within lines 83–200. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Geodesic.lean#L83-L200. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E)





variable {M}





variable (M)

/-- The actual spray is `C¹` at every point of `U × E`. -/
theorem contDiffAt_geodesicField {q : E × E} (hq : q.1 ∈ M.U) :
    ContDiffAt ℝ 1 M.geodesicField q := by
  have hΓ : ContDiffAt ℝ 1 (fun q : E × E => M.Γ q.1) q :=
    (M.contDiffAt_Γ hq).comp q contDiffAt_fst
  exact contDiffAt_snd.prodMk ((hΓ.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg





variable {M}

/-- A geodesic gives an integral curve of the actual spray. -/
theorem IsGeodesic.hasDerivAt_prod {γ : ℝ → E} {I : Set ℝ} (h : M.IsGeodesic γ I) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivAt (fun s => (γ s, deriv γ s)) (M.geodesicField (γ t, deriv γ t)) t :=
  (h.hasDerivAt t ht).prodMk (h.hasDerivAt_deriv t ht)

/-- **Local uniqueness** at a parameter where the data agree. -/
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

/-- **Uniqueness of geodesics on the whole common parameter interval.** -/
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

variable (M)

/-- **Local existence of geodesics** of the `C²` metric, for every initial point in `U`, every
initial velocity and every initial parameter. -/
theorem exists_geodesic {x₀ : E} (hx : x₀ ∈ M.U) (v₀ : E) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → E, γ t₀ = x₀ ∧ deriv γ t₀ = v₀ ∧
      M.IsGeodesic γ (Ioo (t₀ - ε) (t₀ + ε)) := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (M.contDiffAt_geodesicField (q := (x₀, v₀))
      hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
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
  have hU : γ ⁻¹' M.U ∈ 𝓝 t₀ :=
    hcont.preimage_mem_nhds (M.isOpen_U.mem_nhds (by simp [γ, hα0, hx]))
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

end LorentzMetricC2

end SingularityLab.Geometry



-- Prove2me | Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
-- name    : SingularityLab_C2Context_Geometry_C2Spacetime
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:11:21.860257+00:00
-- url     : https://prove2.me/theorems/f1674a1c-5d7d-5fc3-a8b4-43b7fdd76a4c
-- title:
--   Existence and uniqueness of actual maximal affine spacetime geodesics
-- statement:
--   The retained proved results transfer coordinate geodesic solutions through legal chart changes, identify overlapping solutions with the same initial data, and construct an actual maximal affine spacetime geodesic through the prescribed initial position and velocity.
--
--   The resulting parameter set, initial-data conditions, extension property and chart-domain restrictions remain explicit. These proofs supply the existence needed by the chosen maximal-geodesic family definitions.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Spacetime.lean, retained declarations within lines 48–433. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Spacetime.lean#L48-L433. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



namespace LorentzMetricC2

/-- `Γ` only depends on the metric near the point. -/
theorem Γ_eq_of_eqOn {M₁ M₂ : LorentzMetricC2 E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {x : E} (hx : x ∈ W) : M₁.Γ x = M₂.Γ x := by
  have hd : fderiv ℝ M₁.g x = fderiv ℝ M₂.g x :=
    Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hW.mem_nhds hx) h)
  simp only [Γ, h hx, hd]





/-- Geodesics only depend on the metric near the curve. -/
theorem IsGeodesic.of_eqOn {M₁ M₂ : LorentzMetricC2 E} {W : Set E} (hW : IsOpen W)
    (h : EqOn M₁.g M₂.g W) {γ : ℝ → E} {I : Set ℝ} (hγ : M₁.IsGeodesic γ I)
    (hγW : ∀ t ∈ I, γ t ∈ W) (hWU : W ⊆ M₂.U) : M₂.IsGeodesic γ I :=
  ⟨hγ.isOpen, hγ.isPreconnected, hγ.nonempty, fun t ht => hWU (hγW t ht), hγ.hasDerivAt,
    fun t ht => by rw [← Γ_eq_of_eqOn hW h (hγW t ht)]; exact hγ.hasDerivAt_deriv t ht⟩



/-- Restriction of a geodesic to an open connected nonempty subinterval. -/
theorem IsGeodesic.mono {M : LorentzMetricC2 E} {γ : ℝ → E} {I J : Set ℝ} (h : M.IsGeodesic γ I)
    (hJ : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty) (hJI : J ⊆ I) :
    M.IsGeodesic γ J :=
  ⟨hJ, hJc, hJn, fun t ht => h.mem_U t (hJI ht), fun t ht => h.hasDerivAt t (hJI ht),
    fun t ht => h.hasDerivAt_deriv t (hJI ht)⟩

/-- Geodesics are a local notion: equality with a geodesic near each parameter suffices. -/
theorem IsGeodesic.of_local {M : LorentzMetricC2 E} {γ : ℝ → E} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hloc : ∀ t ∈ J, ∃ (c : ℝ → E) (K : Set ℝ), t ∈ K ∧ M.IsGeodesic c K ∧ EqOn γ c K) :
    M.IsGeodesic γ J := by
  refine ⟨hJ, hJc, hJn, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨c, K, htK, hc, heq⟩ := hloc t ht
    rw [heq htK]; exact hc.mem_U t htK
  · obtain ⟨c, K, htK, hc, heq⟩ := hloc t ht
    have hev : γ =ᶠ[𝓝 t] c := Filter.mem_of_superset (hc.isOpen.mem_nhds htK) heq
    rw [hev.deriv_eq]
    exact (hc.hasDerivAt t htK).congr_of_eventuallyEq hev
  · obtain ⟨c, K, htK, hc, heq⟩ := hloc t ht
    have hev : γ =ᶠ[𝓝 t] c := Filter.mem_of_superset (hc.isOpen.mem_nhds htK) heq
    have hdev : deriv γ =ᶠ[𝓝 t] deriv c :=
      Filter.mem_of_superset (hc.isOpen.mem_nhds htK) fun s hs => by
        have h' : γ =ᶠ[𝓝 s] c := Filter.mem_of_superset (hc.isOpen.mem_nhds hs) heq
        exact h'.deriv_eq
    rw [hdev.self_of_nhds, heq htK]
    exact (hc.hasDerivAt_deriv t htK).congr_of_eventuallyEq hdev

/-- Geodesics only depend on the curve on the (open) parameter set. -/
theorem IsGeodesic.congr {M : LorentzMetricC2 E} {γ γ' : ℝ → E} {I : Set ℝ}
    (h : M.IsGeodesic γ I) (heq : EqOn γ γ' I) : M.IsGeodesic γ' I :=
  IsGeodesic.of_local h.isOpen h.isPreconnected h.nonempty fun _ ht => ⟨γ, I, ht, h, heq.symm⟩

end LorentzMetricC2

namespace LorentzSpacetimeC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]
variable (S : LorentzSpacetimeC2 E X)



/-- On the overlap, the SG-18 pullback by the actual transition is the chart metric. -/
theorem transitionChart_pullback_g {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) :
    EqOn (S.transitionChart he he').pullback.g (S.metric e he).g (transition e e').source :=
  fun y hy => (S.compat e he e' he' y hy).symm



/-- **Chart-change law for geodesics** between two atlas charts. -/
theorem geodesic_transition {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {c : ℝ → E} {J : Set ℝ} (hc : (S.metric e he).IsGeodesic c J)
    (hcV : ∀ t ∈ J, c t ∈ (transition e e').source) :
    (S.metric e' he').IsGeodesic (fun t => transition e e' (c t)) J := by
  have h := LorentzMetricC2.IsGeodesic.of_eqOn (transition e e').open_source
    (fun y hy => (S.transitionChart_pullback_g he he' hy).symm) hc hcV (fun y hy => hy)
  exact (S.transitionChart he he').isGeodesic_comp h







/-- **Gluing**: a space-time geodesic is an actual chart geodesic in every atlas chart, on every
nonempty open connected subinterval mapped into that chart. -/
theorem IsSpacetimeGeodesic.chart {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {e' : OpenPartialHomeomorph X E} (he' : e' ∈ atlas E X) {J : Set ℝ} (hJ : IsOpen J)
    (hJc : IsPreconnected J) (hJn : J.Nonempty) (hJI : J ⊆ I) (hJe : ∀ s ∈ J, γ s ∈ e'.source) :
    (S.metric e' he').IsGeodesic (fun s => e' (γ s)) J := by
  refine LorentzMetricC2.IsGeodesic.of_local hJ hJc hJn fun t ht => ?_
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t (hJI ht)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hgeo.isOpen.inter hJ) t ⟨htK, ht⟩
  set L := Ioo (t - ε) (t + ε)
  have hLsub : L ⊆ K ∩ J := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have htL : t ∈ L := ⟨by linarith, by linarith⟩
  have hgL := hgeo.mono isOpen_Ioo isPreconnected_Ioo ⟨t, htL⟩ fun s hs => (hLsub hs).1
  have hcV : ∀ s ∈ L, e (γ s) ∈ (transition e e').source := fun s hs =>
    mem_transition_source (hKe s (hLsub hs).1) (hJe s (hLsub hs).2)
  refine ⟨fun s => transition e e' (e (γ s)), L, htL, S.geodesic_transition he he' hgL hcV,
    fun s hs => ?_⟩
  simp only [transition_apply_chart (hKe s (hLsub hs).1)]



theorem IsSpacetimeGeodesic.continuousAt {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t : ℝ} (ht : t ∈ I) : ContinuousAt γ t := by
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t ht
  have hKn : K ∈ 𝓝 t := hgeo.isOpen.mem_nhds htK
  have hc : ContinuousAt (fun s => e (γ s)) t := (hgeo.hasDerivAt t htK).continuousAt
  have hsymm : ContinuousAt e.symm (e (γ t)) := e.continuousAt_symm (e.map_source (hKe t htK))
  have := ContinuousAt.comp (g := e.symm) (f := fun s => e (γ s)) (x := t) hsymm hc
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hKn] with s hs
  simp only [Function.comp_apply, e.left_inv (hKe s hs)]

theorem IsSpacetimeGeodesic.curveDiffAt {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {t : ℝ} (ht : t ∈ I) : CurveDiffAt (E := E) γ t := by
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t ht
  exact curveDiffAt_of_chart (h.continuousAt S ht) he (hKe t htK)
    (hgeo.hasDerivAt t htK).differentiableAt



/-- A small open interval around `t ∈ I` inside `I` on which `γ` stays in the chart `e`. -/
theorem exists_Ioo_chart {γ : ℝ → X} {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    (hγ : ContinuousAt γ t) {e : OpenPartialHomeomorph X E} (hte : γ t ∈ e.source) :
    ∃ ε > 0, Ioo (t - ε) (t + ε) ⊆ I ∧ ∀ s ∈ Ioo (t - ε) (t + ε), γ s ∈ e.source := by
  have hN : I ∩ γ ⁻¹' e.source ∈ 𝓝 t :=
    Filter.inter_mem (hI.mem_nhds ht) (hγ.preimage_mem_nhds (e.open_source.mem_nhds hte))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε, hε, fun s hs => (hball ?_).1, fun s hs => (hball ?_).2⟩ <;>
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]

/-- A space-time geodesic is a chart geodesic on every small interval in a chart. -/
theorem IsSpacetimeGeodesic.chart_Ioo {γ : ℝ → X} {I : Set ℝ} (h : S.IsSpacetimeGeodesic γ I)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {t ε : ℝ} (hε : 0 < ε)
    (hsub : Ioo (t - ε) (t + ε) ⊆ I) (hse : ∀ s ∈ Ioo (t - ε) (t + ε), γ s ∈ e.source) :
    (S.metric e he).IsGeodesic (fun s => e (γ s)) (Ioo (t - ε) (t + ε)) :=
  h.chart S he isOpen_Ioo isPreconnected_Ioo ⟨t, by constructor <;> linarith⟩ hsub hse

/-- Velocities at a common point agree iff their readings in a common chart agree. -/
theorem vel_eq_iff_deriv {γ₁ γ₂ : ℝ → X} {r : ℝ} (hd₁ : CurveDiffAt (E := E) γ₁ r)
    (hd₂ : CurveDiffAt (E := E) γ₂ r) (hx : γ₁ r = γ₂ r) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (h1e : γ₁ r ∈ e.source) :
    deriv (fun s => e (γ₁ s)) r = deriv (fun s => e (γ₂ s)) r ↔
      vel (E := E) γ₁ r = vel γ₂ r := by
  have h2e : γ₂ r ∈ e.source := hx ▸ h1e
  rw [deriv_chart hd₁ he h1e, deriv_chart hd₂ he h2e]
  simp only [rep, ← hx]
  exact (trD_injective (chart_mem_atlas E (γ₁ r)) he (mem_chart_source E (γ₁ r)) h1e).eq_iff



/-- Two space-time geodesics through the same point, read in one chart near that parameter. -/
theorem geodesic_chart_pair {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ} (h₁ : S.IsSpacetimeGeodesic γ₁ I₁)
    (h₂ : S.IsSpacetimeGeodesic γ₂ I₂) {s : ℝ} (hs₁ : s ∈ I₁) (hs₂ : s ∈ I₂)
    (hx : γ₁ s = γ₂ s) :
    ∃ ε > 0, Ioo (s - ε) (s + ε) ⊆ I₁ ∩ I₂ ∧
      (∀ r ∈ Ioo (s - ε) (s + ε), γ₁ r ∈ (chartAt E (γ₁ s)).source ∧
        γ₂ r ∈ (chartAt E (γ₁ s)).source) ∧
      (S.metric _ (chart_mem_atlas E (γ₁ s))).IsGeodesic (fun r => chartAt E (γ₁ s) (γ₁ r))
        (Ioo (s - ε) (s + ε)) ∧
      (S.metric _ (chart_mem_atlas E (γ₁ s))).IsGeodesic (fun r => chartAt E (γ₁ s) (γ₂ r))
        (Ioo (s - ε) (s + ε)) := by
  set c := chartAt E (γ₁ s)
  have hc : c ∈ atlas E X := chart_mem_atlas E (γ₁ s)
  have h1c : γ₁ s ∈ c.source := mem_chart_source E (γ₁ s)
  have h2c : γ₂ s ∈ c.source := hx ▸ h1c
  obtain ⟨ε₁, hε₁, hsub₁, hse₁⟩ := exists_Ioo_chart h₁.1 hs₁ (h₁.continuousAt S hs₁) h1c
  obtain ⟨ε₂, hε₂, hsub₂, hse₂⟩ := exists_Ioo_chart h₂.1 hs₂ (h₂.continuousAt S hs₂) h2c
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hI₁ : Ioo (s - ε) (s + ε) ⊆ Ioo (s - ε₁) (s + ε₁) :=
    Ioo_subset_Ioo (by linarith [min_le_left ε₁ ε₂]) (by linarith [min_le_left ε₁ ε₂])
  have hI₂ : Ioo (s - ε) (s + ε) ⊆ Ioo (s - ε₂) (s + ε₂) :=
    Ioo_subset_Ioo (by linarith [min_le_right ε₁ ε₂]) (by linarith [min_le_right ε₁ ε₂])
  refine ⟨ε, hε, fun r hr => ⟨hsub₁ (hI₁ hr), hsub₂ (hI₂ hr)⟩,
    fun r hr => ⟨hse₁ r (hI₁ hr), hse₂ r (hI₂ hr)⟩,
    h₁.chart_Ioo S hc hε (hI₁.trans hsub₁) fun r hr => hse₁ r (hI₁ hr),
    h₂.chart_Ioo S hc hε (hI₂.trans hsub₂) fun r hr => hse₂ r (hI₂ hr)⟩

/-- **Uniqueness of space-time geodesics on the whole common parameter set** (`X` Hausdorff):
equal position and velocity at one parameter imply equality on `I₁ ∩ I₂`; the curves may leave
every chart. -/
theorem IsSpacetimeGeodesic.eqOn {γ₁ γ₂ : ℝ → X} {I₁ I₂ : Set ℝ}
    (h₁ : S.IsSpacetimeGeodesic γ₁ I₁) (h₂ : S.IsSpacetimeGeodesic γ₂ I₂) {t₀ : ℝ}
    (ht₁ : t₀ ∈ I₁) (ht₂ : t₀ ∈ I₂) (hx : γ₁ t₀ = γ₂ t₀) (hv : vel (E := E) γ₁ t₀ = vel γ₂ t₀) :
    EqOn γ₁ γ₂ (I₁ ∩ I₂) ∧ EqOn (vel (E := E) γ₁) (vel γ₂) (I₁ ∩ I₂) := by
  set A : Set ℝ := {s | γ₁ s = γ₂ s ∧ vel (E := E) γ₁ s = vel γ₂ s}
  have key : I₁ ∩ I₂ ⊆ A := by
    refine subset_of_open_closed (isPreconnected_inter_real h₁.2.1 h₂.2.1) ?_ ?_ ⟨ht₁, ht₂⟩
      ⟨hx, hv⟩
    · rintro s ⟨hs₁, hs₂⟩ ⟨hxs, hvs⟩
      obtain ⟨ε, hε, hsub, hmem, hg₁, hg₂⟩ := S.geodesic_chart_pair h₁ h₂ hs₁ hs₂ hxs
      have hsL : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
      have hc := chart_mem_atlas E (γ₁ s)
      have hd := (vel_eq_iff_deriv (h₁.curveDiffAt S hs₁) (h₂.curveDiffAt S hs₂) hxs hc
        (mem_chart_source E (γ₁ s))).2 hvs
      obtain ⟨e1, e2⟩ := hg₁.eqOn hg₂ hsL hsL (by simp only [hxs]) hd
      filter_upwards [isOpen_Ioo.mem_nhds hsL] with r hr
      have hxr : γ₁ r = γ₂ r :=
        (chartAt E (γ₁ s)).injOn (hmem r hr).1 (hmem r hr).2 (e1 ⟨hr, hr⟩)
      exact ⟨hxr, (vel_eq_iff_deriv (h₁.curveDiffAt S (hsub hr).1)
        (h₂.curveDiffAt S (hsub hr).2) hxr hc (hmem r hr).1).1 (e2 ⟨hr, hr⟩)⟩
    · rintro s ⟨hs₁, hs₂⟩ hfreq
      have hxs : γ₁ s = γ₂ s :=
        tendsto_nhds_unique_of_frequently_eq (h₁.continuousAt S hs₁) (h₂.continuousAt S hs₂)
          (hfreq.mono fun r hr => hr.1)
      obtain ⟨ε, hε, hsub, hmem, hg₁, hg₂⟩ := S.geodesic_chart_pair h₁ h₂ hs₁ hs₂ hxs
      have hsL : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
      have hc := chart_mem_atlas E (γ₁ s)
      refine ⟨hxs, (vel_eq_iff_deriv (h₁.curveDiffAt S hs₁) (h₂.curveDiffAt S hs₂) hxs hc
        (mem_chart_source E (γ₁ s))).1 ?_⟩
      refine tendsto_nhds_unique_of_frequently_eq (hg₁.hasDerivAt_deriv s hsL).continuousAt
        (hg₂.hasDerivAt_deriv s hsL).continuousAt ?_
      refine (hfreq.and_eventually (isOpen_Ioo.mem_nhds hsL)).mono fun r ⟨⟨hxr, hvr⟩, hr⟩ => ?_
      exact (vel_eq_iff_deriv (h₁.curveDiffAt S (hsub hr).1) (h₂.curveDiffAt S (hsub hr).2) hxr
        hc (hmem r hr).1).2 hvr
  exact ⟨fun s hs => (key hs).1, fun s hs => (key hs).2⟩



/-- **Local existence** of space-time geodesics with arbitrary initial data `(p, v)` at `t₀`
(including `v = 0`): the SG-17 `C²` IVP in `chartAt p`, mapped back to `X` by the chart inverse. -/
theorem exists_spacetimeGeodesic (p : X) (v : E) (t₀ : ℝ) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → X, γ t₀ = p ∧ vel γ t₀ = v ∧
      S.IsSpacetimeGeodesic γ (Ioo (t₀ - ε) (t₀ + ε)) := by
  set c := chartAt E p
  have hc : c ∈ atlas E X := chart_mem_atlas E p
  have hpU : c p ∈ (S.metric c hc).U := by
    rw [S.domain]; exact c.map_source (mem_chart_source E p)
  obtain ⟨ε, hε, σ, hσ0, hσ'0, hσ⟩ := (S.metric c hc).exists_geodesic hpU v t₀
  set γ : ℝ → X := fun s => c.symm (σ s)
  have htgt : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), σ s ∈ c.target := fun s hs => by
    have := hσ.mem_U s hs; rwa [S.domain] at this
  have hsrc : ∀ s ∈ Ioo (t₀ - ε) (t₀ + ε), γ s ∈ c.source := fun s hs => c.map_target (htgt s hs)
  have hcγ : EqOn σ (fun s => c (γ s)) (Ioo (t₀ - ε) (t₀ + ε)) := fun s hs => by
    simp only [γ, c.right_inv (htgt s hs)]
  have hγ0 : γ t₀ = p := by simp only [γ, hσ0, c.left_inv (mem_chart_source E p)]
  have ht₀ : t₀ ∈ Ioo (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, γ, hγ0, ?_, isOpen_Ioo, isPreconnected_Ioo, ⟨t₀, ht₀⟩, fun t ht =>
    ⟨c, hc, Ioo (t₀ - ε) (t₀ + ε), ht, subset_rfl, hsrc, hσ.congr hcγ⟩⟩
  have hev : (fun s => c (γ s)) =ᶠ[𝓝 t₀] σ :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) fun s hs => (hcγ hs).symm
  simp only [vel, hγ0]
  rw [hev.deriv_eq, hσ'0]



/-- A space-time geodesic restricted (or congruent) on a connected open subinterval. -/
theorem IsSpacetimeGeodesic.congr_mono {γ γ' : ℝ → X} {I J : Set ℝ}
    (h : S.IsSpacetimeGeodesic γ I) (hJ : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hJI : J ⊆ I) (heq : EqOn γ γ' J) : S.IsSpacetimeGeodesic γ' J := by
  refine ⟨hJ, hJc, hJn, fun t ht => ?_⟩
  obtain ⟨e, he, K, htK, -, hKe, hgeo⟩ := h.2.2.2 t (hJI ht)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hgeo.isOpen.inter hJ) t ⟨htK, ht⟩
  set L := Ioo (t - ε) (t + ε)
  have hLsub : L ⊆ K ∩ J := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have htL : t ∈ L := ⟨by linarith, by linarith⟩
  refine ⟨e, he, L, htL, fun s hs => (hLsub hs).2,
    fun s hs => heq (hLsub hs).2 ▸ hKe s (hLsub hs).1, ?_⟩
  exact (hgeo.mono isOpen_Ioo isPreconnected_Ioo ⟨t, htL⟩ fun s hs => (hLsub hs).1).congr
    fun s hs => by simp only [heq (hLsub hs).2]

/-- **Maximal extension across charts with the same affine parameter.**  For data `(p, v)` at `t₀`
the domain `I` is the union of the parameter sets of all actual space-time geodesics with these
data; the glued curve is a maximal space-time geodesic (in `X`), and every space-time geodesic with
the same data is a restriction of it. -/
theorem exists_maximal_spacetimeGeodesic (p : X) (v : E) (t₀ : ℝ) :
    ∃ (γ : ℝ → X) (I : Set ℝ),
      I = ⋃₀ {J | ∃ γ' : ℝ → X, S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
        vel (E := E) γ' t₀ = v} ∧
      t₀ ∈ I ∧ γ t₀ = p ∧ vel γ t₀ = v ∧ S.IsMaximalSpacetimeGeodesic γ I ∧
      ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
        vel (E := E) γ' t₀ = v → J ⊆ I ∧ EqOn γ' γ J := by
  classical
  set G : Set (Set ℝ) := {J | ∃ γ' : ℝ → X, S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
    vel (E := E) γ' t₀ = v}
  set I := ⋃₀ G
  have hmem : ∀ t ∈ I, ∃ J γ', S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
      vel (E := E) γ' t₀ = v ∧ t ∈ J := by
    rintro t ⟨J, ⟨γ', hγ'⟩, htJ⟩; exact ⟨J, γ', hγ'.1, hγ'.2.1, hγ'.2.2.1, hγ'.2.2.2, htJ⟩
  obtain ⟨ε₀, hε₀, γ₀, hγ₀0, hγ₀v, hγ₀⟩ := S.exists_spacetimeGeodesic p v t₀
  have ht₀I₀ : t₀ ∈ Ioo (t₀ - ε₀) (t₀ + ε₀) := ⟨by linarith, by linarith⟩
  have ht₀I : t₀ ∈ I := ⟨_, ⟨γ₀, hγ₀, ht₀I₀, hγ₀0, hγ₀v⟩, ht₀I₀⟩
  have hch : ∀ t, ∃ J γ', t ∈ I → (S.IsSpacetimeGeodesic γ' J ∧ t₀ ∈ J ∧ γ' t₀ = p ∧
      vel (E := E) γ' t₀ = v ∧ t ∈ J) := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨J, γ', h⟩ := hmem t ht; exact ⟨J, γ', fun _ => h⟩
    · exact ⟨∅, γ₀, fun h => absurd h ht⟩
  choose Jf γf hf using hch
  set γ : ℝ → X := fun t => γf t t
  have hagree : ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → EqOn γ' γ J := by
    intro γ' J hγ' h0J hp hv t htJ
    have htI : t ∈ I := ⟨J, ⟨γ', hγ', h0J, hp, hv⟩, htJ⟩
    obtain ⟨hg, h0, hp', hv', htJ'⟩ := hf t htI
    exact ((hγ'.eqOn S hg h0J h0 (hp.trans hp'.symm) (hv.trans hv'.symm)).1 ⟨htJ, htJ'⟩)
  have hIo : IsOpen I := isOpen_sUnion fun J ⟨γ', hγ', _⟩ => hγ'.1
  have hIc : IsPreconnected I :=
    isPreconnected_sUnion t₀ G (fun J ⟨_, _, h0, _⟩ => h0) fun J ⟨_, hγ', _⟩ => hγ'.2.1
  have hgeo : S.IsSpacetimeGeodesic γ I := by
    refine ⟨hIo, hIc, ⟨t₀, ht₀I⟩, fun t ht => ?_⟩
    obtain ⟨hg, h0, hp', hv', htJ'⟩ := hf t ht
    have hJI : Jf t ⊆ I := fun r hr => ⟨Jf t, ⟨γf t, hg, h0, hp', hv'⟩, hr⟩
    have hcm := hg.congr_mono S hg.1 hg.2.1 hg.2.2.1 subset_rfl (hagree _ _ hg h0 hp' hv')
    obtain ⟨e, he, K, htK, hKJ, hKe, hK⟩ := hcm.2.2.2 t htJ'
    exact ⟨e, he, K, htK, hKJ.trans hJI, hKe, hK⟩
  have hγ0 : γ t₀ = p := by
    obtain ⟨hg, h0, hp', hv', _⟩ := hf t₀ ht₀I
    rw [← hagree _ _ hg h0 hp' hv' h0]; exact hp'
  have hγv : vel (E := E) γ t₀ = v := by
    obtain ⟨hg, h0, hp', hv', _⟩ := hf t₀ ht₀I
    have hev : γf t₀ =ᶠ[𝓝 t₀] γ :=
      Filter.mem_of_superset (hg.1.mem_nhds h0) (hagree _ _ hg h0 hp' hv')
    rw [← vel_congr hev]; exact hv'
  refine ⟨γ, I, rfl, ht₀I, hγ0, hγv, ⟨hgeo, fun γ' J hγ' hIJ heq => ?_⟩,
    fun γ' J hγ' h0J hp hv => ⟨fun t htJ => ⟨J, ⟨γ', hγ', h0J, hp, hv⟩, htJ⟩,
      hagree γ' J hγ' h0J hp hv⟩⟩
  have hp' : γ' t₀ = p := (heq ht₀I).symm.trans hγ0
  have hv' : vel (E := E) γ' t₀ = v := by
    have hev : γ =ᶠ[𝓝 t₀] γ' := Filter.mem_of_superset (hIo.mem_nhds ht₀I) heq
    rw [← vel_congr hev]; exact hγv
  exact fun t htJ => ⟨J, ⟨γ', hγ', hIJ ht₀I, hp', hv'⟩, htJ⟩









end LorentzSpacetimeC2

end SingularityLab.Geometry



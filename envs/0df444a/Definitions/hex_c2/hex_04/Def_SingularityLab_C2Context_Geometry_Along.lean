-- Prove2me | Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
-- name    : SingularityLab_C2Context_Geometry_Along
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:06:06.33436+00:00
-- url     : https://prove2.me/theorems/c2048186-ca23-5bc9-9826-8db159253f43
-- title:
--   Velocity readings and derivatives along charted curves
-- statement:
--   A curve is read in its actual atlas charts, and its velocity is the derivative of the preferred coordinate reading. The tangent transition operator transports vectors between two legal chart readings of the same point.
--
--   The retained proved identities establish composition, inversion and self-transport, and relate derivatives in arbitrary charts to the same curve velocity. Every such identity keeps its stated chart-domain and differentiability hypotheses.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/Along.lean, retained declarations within lines 50–202. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/Along.lean#L50-L202. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetric



end LorentzMetric

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X]



theorem transition_apply (e e' : OpenPartialHomeomorph X E) (y : E) :
    transition e e' y = e' (e.symm y) := rfl

theorem transition_apply_chart {e e' : OpenPartialHomeomorph X E} {x : X} (hx : x ∈ e.source) :
    transition e e' (e x) = e' x := by
  rw [transition_apply, e.left_inv hx]

theorem mem_transition_source {e e' : OpenPartialHomeomorph X E} {x : X} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) : e x ∈ (transition e e').source := by
  simp only [transition, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage]
  exact ⟨e.map_source hx, by rw [e.left_inv hx]; exact hx'⟩

/-- Derivative of the transition from `e` to `e'` at the point `x` (read at `e x`). -/
noncomputable def trD (e e' : OpenPartialHomeomorph X E) (x : X) : E →L[ℝ] E :=
  fderiv ℝ (transition e e') (e x)

variable [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Near `e x`, the transition `e → e''` factors through `e'`. -/
theorem transition_comp_eventuallyEq {e e' e'' : OpenPartialHomeomorph X E} {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) :
    transition e e'' =ᶠ[𝓝 (e x)] fun y => transition e' e'' (transition e e' y) := by
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' (e'.source ∩ e''.source)) :=
    e.isOpen_inter_preimage_symm (e'.open_source.inter e''.open_source)
  have hmem : e x ∈ e.target ∩ e.symm ⁻¹' (e'.source ∩ e''.source) :=
    ⟨e.map_source hx, by simp only [mem_preimage, e.left_inv hx]; exact ⟨hx', hx''⟩⟩
  filter_upwards [hW.mem_nhds hmem] with y hy
  simp only [transition_apply]
  rw [e'.left_inv hy.2.1]

/-- **Cocycle**: `trD e' e'' ∘ trD e e' = trD e e''`. -/
theorem trD_comp {e e' e'' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) (he'' : e'' ∈ atlas E X) {x : X} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) :
    (trD e' e'' x).comp (trD e e' x) = trD e e'' x := by
  have h1 : DifferentiableAt ℝ (transition e e') (e x) :=
    (transition_contDiffAt he he' (mem_transition_source hx hx')).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (transition e' e'') (transition e e' (e x)) := by
    rw [transition_apply_chart hx]
    exact (transition_contDiffAt he' he'' (mem_transition_source hx' hx'')).differentiableAt
      (by simp)
  simp only [trD]
  rw [(transition_comp_eventuallyEq hx hx' hx'').fderiv_eq]
  have := fderiv_comp (e x) h2 h1
  rw [show (fun y => transition e' e'' (transition e e' y)) = transition e' e'' ∘ transition e e'
    from rfl, this, transition_apply_chart hx]

/-- `trD e e = id`. -/
theorem trD_self {e : OpenPartialHomeomorph X E} {x : X} (hx : x ∈ e.source) :
    trD e e x = ContinuousLinearMap.id ℝ E := by
  have hev : transition e e =ᶠ[𝓝 (e x)] id :=
    Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source hx)) fun y hy => by
      simp only [transition_apply, id]; exact e.right_inv hy
  simp only [trD]
  rw [hev.fderiv_eq, fderiv_id]

theorem trD_inv {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (he' : e' ∈ atlas E X)
    {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (u : E) :
    trD e' e x (trD e e' x u) = u := by
  calc trD e' e x (trD e e' x u) = ((trD e' e x).comp (trD e e' x)) u := rfl
    _ = u := by rw [trD_comp he he' he hx hx' hx, trD_self hx]; rfl

theorem trD_injective {e e' : OpenPartialHomeomorph X E} (he : e ∈ atlas E X)
    (he' : e' ∈ atlas E X) {x : X} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    Function.Injective (trD e e' x) := fun u v h => by
  rw [← trD_inv he he' hx hx' u, ← trD_inv he he' hx hx' v, h]





/-- The chart-`e` representative of a field `V` along `γ` given in preferred charts. -/
noncomputable def rep (e : OpenPartialHomeomorph X E) (γ : ℝ → X) (V : ℝ → E) (t : ℝ) : E :=
  trD (chartAt E (γ t)) e (γ t) (V t)



/-- Velocity of a curve, read in the preferred chart. -/
noncomputable def vel (γ : ℝ → X) (t : ℝ) : E := deriv (fun s => chartAt E (γ t) (γ s)) t











/-- `γ` is continuous at `t` and differentiable at `t` in the preferred chart. -/
def CurveDiffAt (γ : ℝ → X) (t : ℝ) : Prop :=
  ContinuousAt γ t ∧ DifferentiableAt ℝ (fun s => chartAt E (γ t) (γ s)) t

theorem eventually_mem_source {γ : ℝ → X} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (ht : γ t ∈ e.source) : ∀ᶠ s in 𝓝 t, γ s ∈ e.source :=
  hγ.preimage_mem_nhds (e.open_source.mem_nhds ht)

/-- Chart curves of different charts differ by the transition. -/
theorem chart_curve_eventuallyEq {γ : ℝ → X} {t : ℝ} (hγ : ContinuousAt γ t)
    {e e' : OpenPartialHomeomorph X E} (ht : γ t ∈ e.source) :
    (fun s => e' (γ s)) =ᶠ[𝓝 t] fun s => transition e e' (e (γ s)) := by
  filter_upwards [eventually_mem_source hγ ht] with s hs
  rw [transition_apply_chart hs]

/-- **Velocity in any chart**: `(e ∘ γ)'(t) = trD (vel γ t)`. -/
theorem hasDerivAt_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    HasDerivAt (fun s => e (γ s)) (trD (chartAt E (γ t)) e (γ t) (vel γ t)) t := by
  set c := chartAt E (γ t)
  have hτ : DifferentiableAt ℝ (transition c e) (c (γ t)) :=
    (transition_contDiffAt (chart_mem_atlas E (γ t)) he
      (mem_transition_source (mem_chart_source E (γ t)) ht)).differentiableAt (by simp)
  have h := hτ.hasFDerivAt.comp_hasDerivAt t hγ.2.hasDerivAt
  exact h.congr_of_eventuallyEq (chart_curve_eventuallyEq hγ.1 (mem_chart_source E (γ t)))



theorem deriv_chart {γ : ℝ → X} {t : ℝ} (hγ : CurveDiffAt (E := E) γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source) :
    deriv (fun s => e (γ s)) t = rep e γ (vel γ) t :=
  (hasDerivAt_chart hγ he ht).deriv

/-- Curve differentiability can be checked in any chart. -/
theorem curveDiffAt_of_chart {γ : ℝ → X} {t : ℝ} (hγ : ContinuousAt γ t)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) (ht : γ t ∈ e.source)
    (hd : DifferentiableAt ℝ (fun s => e (γ s)) t) : CurveDiffAt (E := E) γ t := by
  refine ⟨hγ, ?_⟩
  have hτ : DifferentiableAt ℝ (transition e (chartAt E (γ t))) (e (γ t)) :=
    (transition_contDiffAt he (chart_mem_atlas E (γ t))
      (mem_transition_source ht (mem_chart_source E (γ t)))).differentiableAt (by simp)
  exact (hτ.comp t hd).congr_of_eventuallyEq (chart_curve_eventuallyEq hγ ht)









namespace LorentzSpacetime

variable [T2Space X] [SecondCountableTopology X] [Fact (Module.finrank ℝ E = 4)]








































end LorentzSpacetime

end SingularityLab.Geometry



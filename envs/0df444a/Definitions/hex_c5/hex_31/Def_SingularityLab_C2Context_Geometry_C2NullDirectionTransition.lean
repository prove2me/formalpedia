-- Prove2me | Definitions.hex_c5.hex_31.Def_SingularityLab_C2Context_Geometry_C2NullDirectionTransition
-- name    : SingularityLab_C2Context_Geometry_C2NullDirectionTransition
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:25:02.537331+00:00
-- url     : https://prove2.me/theorems/c531a13d-af24-5deb-bd9a-2adcdcfbff8c
-- title:
--   Normalized chart directions and their transition cocycle
-- statement:
--   Chart directions are normalized using the real norm, and actual tangent transition maps induce the renormalized change of direction between overlapping charts. Unit-norm assertions retain the nonzero-vector hypotheses required by normalization.
--
--   The included proofs give positive-rescaling invariance, inverse and self-transition identities, the three-chart cocycle, and the stated continuity properties.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2NullDirectionTransition.lean, retained declarations within lines 12–125. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2NullDirectionTransition.lean#L12-L125. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_55.hex_8f.Def_SingularityLab_C2Context_Geometry_C2OrientedTrappedFocal


set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm normalization is used only as a continuous operation away from zero. -/
noncomputable def c2UnitDirection (v : E) : E := ‖v‖⁻¹ • v

theorem c2UnitDirection_pos_smul (v : E) {a : ℝ} (ha : 0 < a) :
    c2UnitDirection (a • v) = c2UnitDirection v := by
  simp only [c2UnitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem c2UnitDirection_norm {v : E} (hv : v ≠ 0) : ‖c2UnitDirection v‖ = 1 := by
  simp [c2UnitDirection, norm_smul, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem c2UnitDirection_eq_self {v : E} (hv : ‖v‖ = 1) : c2UnitDirection v = v := by
  simp [c2UnitDirection, hv]

theorem continuousAt_c2UnitDirection {v : E} (hv : v ≠ 0) :
    ContinuousAt (c2UnitDirection : E → E) v :=
  ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id)

/-- Normalizing after each actual linear chart map agrees with one final normalization. -/
theorem c2UnitDirection_comp (L M : E →L[ℝ] E) (v : E) :
    c2UnitDirection (M (c2UnitDirection (L v))) = c2UnitDirection ((M.comp L) v) := by
  by_cases h : L v = 0
  · simp [c2UnitDirection, h]
  · change c2UnitDirection (M (‖L v‖⁻¹ • L v)) = c2UnitDirection (M (L v))
    rw [map_smul]
    exact c2UnitDirection_pos_smul _ (inv_pos.mpr (norm_pos_iff.mpr h))

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X]
  [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

/-- Actual tangent-chart transport followed by explicit target-chart norm normalization. -/
noncomputable def c2UnitChartTransport (e e' : OpenPartialHomeomorph X E) (x : X) (v : E) : E :=
  c2UnitDirection (trD e e' x v)

theorem c2UnitChartTransport_cocycle {e e' e'' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) (he'' : e'' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) (hx'' : x ∈ e''.source) (v : E) :
    c2UnitChartTransport e' e'' x (c2UnitChartTransport e e' x v) =
      c2UnitChartTransport e e'' x v := by
  unfold c2UnitChartTransport
  rw [c2UnitDirection_comp, trD_comp he he' he'' hx hx' hx'']

theorem c2UnitChartTransport_self {e : OpenPartialHomeomorph X E} {x : X}
    (hx : x ∈ e.source) {v : E} (hv : ‖v‖ = 1) : c2UnitChartTransport e e x v = v := by
  simp only [c2UnitChartTransport, trD_self hx, ContinuousLinearMap.id_apply]
  exact c2UnitDirection_eq_self hv

theorem c2UnitChartTransport_inverse {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) {v : E} (hv : ‖v‖ = 1) :
    c2UnitChartTransport e' e x (c2UnitChartTransport e e' x v) = v := by
  rw [c2UnitChartTransport_cocycle he he' he hx hx' hx]
  exact c2UnitChartTransport_self hx hv

/-- The normalized actual transition is jointly continuous in base point and nonzero vector
on the overlap. The chosen chart norm need not be differentiable. -/
theorem continuousAt_c2UnitChartTransport {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) {v : E} (hv : v ≠ 0) :
    ContinuousAt (fun p : X × E => c2UnitChartTransport e e' p.1 p.2) (x, v) := by
  have htrans := transition_contDiffAt he he' (mem_transition_source hx hx')
  have hD : ContinuousAt (fun y : X => trD e e' y) x :=
    (htrans.continuousAt_fderiv (by simp)).comp (e.continuousAt hx)
  have hfst : ContinuousAt (fun p : X × E => p.1) (x, v) := continuousAt_fst
  have hDp : ContinuousAt (fun p : X × E => trD e e' p.1) (x, v) :=
    hD.comp_of_eq hfst rfl
  have happly : ContinuousAt (fun p : X × E => trD e e' p.1 p.2) (x, v) :=
    hDp.clm_apply continuousAt_snd
  have hne : trD e e' x v ≠ 0 := by
    intro h
    apply hv
    apply trD_injective he he' hx hx'
    simpa only [map_zero] using h
  exact (continuousAt_c2UnitDirection hne).comp_of_eq happly rfl

/-- At a fixed overlap point, norm-renormalized tangent transport is an actual sphere
homeomorphism. Labels of the two surface normal directions play no role. -/
noncomputable def c2UnitSphereChartHomeomorph {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {x : X}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    {v : E // ‖v‖ = 1} ≃ₜ {v : E // ‖v‖ = 1} where
  toFun v := ⟨c2UnitChartTransport e e' x v, c2UnitDirection_norm (by
    intro h
    have hv0 : (v : E) ≠ 0 := ne_zero_of_norm_ne_zero (by rw [v.2]; exact one_ne_zero)
    apply hv0
    apply trD_injective he he' hx hx'
    simpa only [map_zero] using h)⟩
  invFun v := ⟨c2UnitChartTransport e' e x v, c2UnitDirection_norm (by
    intro h
    have hv0 : (v : E) ≠ 0 := ne_zero_of_norm_ne_zero (by rw [v.2]; exact one_ne_zero)
    apply hv0
    apply trD_injective he' he hx' hx
    simpa only [map_zero] using h)⟩
  left_inv v := Subtype.ext (c2UnitChartTransport_inverse he he' hx hx' v.2)
  right_inv v := Subtype.ext (c2UnitChartTransport_inverse he' he hx' hx v.2)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro v
    have hv0 : (v : E) ≠ 0 := ne_zero_of_norm_ne_zero (by rw [v.2]; exact one_ne_zero)
    have hp : ContinuousAt (fun w : {v : E // ‖v‖ = 1} => (x, (w : E))) v :=
      continuousAt_const.prodMk continuous_subtype_val.continuousAt
    exact (continuousAt_c2UnitChartTransport he he' hx hx' hv0).comp_of_eq hp rfl
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro v
    have hv0 : (v : E) ≠ 0 := ne_zero_of_norm_ne_zero (by rw [v.2]; exact one_ne_zero)
    have hp : ContinuousAt (fun w : {v : E // ‖v‖ = 1} => (x, (w : E))) v :=
      continuousAt_const.prodMk continuous_subtype_val.continuousAt
    exact (continuousAt_c2UnitChartTransport he' he hx' hx hv0).comp_of_eq hp rfl

end SingularityLab.Geometry



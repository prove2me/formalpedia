-- Prove2me | Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
-- name    : SingularityLab_C2Context_Geometry_C2Metric
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:04:44.314717+00:00
-- url     : https://prove2.me/theorems/b6d9e3bc-f5dc-5234-b3ae-6a757937e904
-- title:
--   Regularity and compatibility of the actual C² connection
-- statement:
--   The retained proved lemmas extract metric symmetry, invertibility and the needed differentiability of the metric and inverse metric from the actual C² Lorentz metric data. They establish the specified Christoffel regularity, metric compatibility, symmetry and uniqueness identities under their explicit legal-point hypotheses.
--
--   These proofs are required by the coordinate-change and geodesic constructions contained in the statement context.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Metric.lean, retained declarations within lines 31–108. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Metric.lean#L31-L108. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LorentzMetricC2

variable (M : LorentzMetricC2 E) {x : E}

theorem symm (hx : x ∈ M.U) (u v : E) : M.g x u v = M.g x v u := (M.lorentz x hx).symm u v

theorem contDiffAt_g (hx : x ∈ M.U) : ContDiffAt ℝ 2 M.g x :=
  M.c2.contDiffAt (M.isOpen_U.mem_nhds hx)

theorem differentiableAt_g (hx : x ∈ M.U) : DifferentiableAt ℝ M.g x :=
  (M.contDiffAt_g hx).differentiableAt (by simp)

/-- `Dg` is `C¹` near every point of `U` (one derivative of a `C²` field). -/
theorem contDiffAt_fderiv_g (hx : x ∈ M.U) : ContDiffAt ℝ 1 (fderiv ℝ M.g) x :=
  (M.contDiffAt_g hx).fderiv_right (by norm_num)



/-- The metric derivative is symmetric in its last two slots. -/
theorem Dg_symm (hx : x ∈ M.U) (z u v : E) :
    fderiv ℝ M.g x z u v = fderiv ℝ M.g x z v u := by
  have h : (fun y => M.g y u v) =ᶠ[𝓝 x] (fun y => M.g y v u) :=
    Filter.mem_of_superset (M.isOpen_U.mem_nhds hx) fun y hy => M.symm hy u v
  have h2 := congrArg (fun L => L z) (h.fderiv_eq (𝕜 := ℝ))
  rwa [fderiv_apply₂ (M.differentiableAt_g hx), fderiv_apply₂ (M.differentiableAt_g hx)] at h2

variable [FiniteDimensional ℝ E]

theorem isInvertible (hx : x ∈ M.U) : (M.g x).IsInvertible := (M.lorentz x hx).isInvertible

/-- The inverse metric is `C²` near every point of `U`. -/
theorem contDiffAt_inverse_g (hx : x ∈ M.U) :
    ContDiffAt ℝ 2 (fun y => (M.g y).inverse) x :=
  (M.isInvertible hx).contDiffAt_map_inverse.comp x (M.contDiffAt_g hx)



/-- **Koszul characterisation** of the constructed Christoffel map. -/
theorem g_Γ (hx : x ∈ M.U) (u v w : E) :
    M.g x (M.Γ x u v) w =
      (1 / 2) * (fderiv ℝ M.g x u v w + fderiv ℝ M.g x v u w - fderiv ℝ M.g x w u v) := by
  simp only [Γ, coe_comp, Function.comp_apply, compL_apply]
  rw [(M.isInvertible hx).self_apply_inverse, koszulL_apply]

/-- **Torsion free**: `Γ x u v = Γ x v u`. -/
theorem Γ_symm (hx : x ∈ M.U) (u v : E) : M.Γ x u v = M.Γ x v u := by
  apply (M.lorentz x hx).injective
  ext w
  rw [M.g_Γ hx, M.g_Γ hx, M.Dg_symm hx w u v]
  ring

/-- **Metric compatibility**: `Dg x z v w = g(Γ(z,v), w) + g(v, Γ(z,w))`. -/
theorem compat (hx : x ∈ M.U) (z v w : E) :
    fderiv ℝ M.g x z v w = M.g x (M.Γ x z v) w + M.g x v (M.Γ x z w) := by
  rw [M.symm hx v, M.g_Γ hx, M.g_Γ hx, M.Dg_symm hx v z w, M.Dg_symm hx w z v,
    M.Dg_symm hx z w v]
  ring

/-- **Uniqueness**: a torsion-free, metric compatible bilinear `C` at `x` equals `Γ x`. -/
theorem Γ_unique (hx : x ∈ M.U) (C : E →L[ℝ] E →L[ℝ] E) (hCs : ∀ u v, C u v = C v u)
    (hCc : ∀ z v w, fderiv ℝ M.g x z v w = M.g x (C z v) w + M.g x v (C z w)) :
    C = M.Γ x := by
  ext u v
  apply (M.lorentz x hx).injective
  ext w
  rw [M.g_Γ hx, hCc u v w, hCc v u w, hCc w u v, hCs v u, hCs w u, M.symm hx v (C u w),
    M.symm hx u (C v w), M.symm hx u (C w v), hCs w v]
  ring

/-- **The Christoffel map is `C¹`** near every point of `U` (from `g ∈ C²` and the inverse). -/
theorem contDiffAt_Γ (hx : x ∈ M.U) : ContDiffAt ℝ 1 M.Γ x := by
  have h1 : ContDiffAt ℝ 1 (fun y => (M.g y).inverse) x :=
    (M.contDiffAt_inverse_g hx).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun y => compL ℝ E (E →L[ℝ] ℝ) E (M.g y).inverse) x := by
    have hL : ContDiff ℝ 1 (compL ℝ E (E →L[ℝ] ℝ) E) := ContinuousLinearMap.contDiff _
    exact hL.contDiffAt.comp x h1
  have h3 : ContDiffAt ℝ 1 (fun y => koszulL (fderiv ℝ M.g y)) x := by
    have hK : ContDiff ℝ 1 (koszulL (E := E)) := ContinuousLinearMap.contDiff _
    exact hK.contDiffAt.comp x (M.contDiffAt_fderiv_g hx)
  exact h2.clm_comp h3











end LorentzMetricC2

end SingularityLab.Geometry



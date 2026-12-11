-- Prove2me | Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
-- name    : SingularityLab_C2Context_Geometry_C2Defs
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:02:44.382451+00:00
-- url     : https://prove2.me/theorems/4c967d1b-2637-5c0d-b73c-4874419c80ae
-- title:
--   C² Lorentz metric, connection, curvature and affine geodesics
-- statement:
--   A C² Lorentz metric consists of an open coordinate domain and a twice continuously differentiable field of Lorentzian continuous bilinear forms on that domain. Its actual inverse-metric and differentiated-metric expressions define the Christoffel connection, covariant derivative, Riemann curvature and Ricci contraction.
--
--   The affine geodesic predicate records the actual first and second derivative equations on its parameter set. These are geometric definitions, with their domain and regularity conditions retained in the original types.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/C2Defs.lean, retained declarations within lines 32–89. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/C2Defs.lean#L32-L89. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Geometry/C2Defs.lean#L32-L89 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C²` Lorentz metric on an open coordinate domain `U ⊆ E` (coordinate-local model).
The only fields are the domain, the metric field, its `C²` regularity and the signature. -/
structure LorentzMetricC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- the coordinate domain -/
  U : Set E
  isOpen_U : IsOpen U
  /-- the metric field -/
  g : E → E →L[ℝ] E →L[ℝ] ℝ
  /-- exactly `C²` regularity on `U` -/
  c2 : ContDiffOn ℝ 2 g U
  lorentz : ∀ x ∈ U, IsLorentzian (g x)

namespace LorentzMetricC2

variable [FiniteDimensional ℝ E] (M : LorentzMetricC2 E)

/-- **Christoffel map** constructed from the metric (Koszul formula and the inverse of `g x`):
`Γ x u v = (g x)⁻¹ (koszul (Dg x) u v)`. -/
noncomputable def Γ (x : E) : E →L[ℝ] E →L[ℝ] E :=
  compL ℝ E (E →L[ℝ] ℝ) E (M.g x).inverse ∘L koszulL (fderiv ℝ M.g x)



/-- Riemann tensor of the constructed connection (frozen convention
`R(X,Y)Z = ∇_X∇_Y Z − ∇_Y∇_X Z − ∇_[X,Y] Z`), pointwise coordinate formula. -/
noncomputable def riem (x u v w : E) : E :=
  fderiv ℝ M.Γ x u v w - fderiv ℝ M.Γ x v u w + M.Γ x u (M.Γ x v w) - M.Γ x v (M.Γ x u w)

/-- `u ↦ riem x u v w` as an actual linear map. -/
noncomputable def riemOp (x v w : E) : E →ₗ[ℝ] E where
  toFun u := M.riem x u v w
  map_add' u u' := by
    simp only [riem, map_add, _root_.add_apply]
    abel
  map_smul' c u := by
    simp only [riem, map_smul, _root_.smul_apply, RingHom.id_apply, smul_sub, smul_add]



/-- **Ricci tensor** `Ric(v,w) = tr (u ↦ R(u,v)w)` (Mathlib's `LinearMap.trace`). -/
noncomputable def ricci (x v w : E) : ℝ := LinearMap.trace ℝ E (M.riemOp x v w)

/-- Covariant derivative of a vector field `V` along a curve `γ`. -/
noncomputable def covD (γ V : ℝ → E) (t : ℝ) : E := deriv V t + M.Γ (γ t) (deriv γ t) (V t)

/-- **Geodesic** on a nonempty open connected parameter interval `I`: `γ(I) ⊆ U`, the actual
velocity `deriv γ` is a derivative of `γ`, and `(deriv γ)' = −Γ(γ)(γ', γ')` on `I`. -/
structure IsGeodesic (γ : ℝ → E) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  isPreconnected : IsPreconnected I
  nonempty : I.Nonempty
  mem_U : ∀ t ∈ I, γ t ∈ M.U
  hasDerivAt : ∀ t ∈ I, HasDerivAt γ (deriv γ t) t
  hasDerivAt_deriv : ∀ t ∈ I, HasDerivAt (deriv γ) (-M.Γ (γ t) (deriv γ t) (deriv γ t)) t

/-- The actual first-order geodesic spray on `E × E`: `(x, v) ↦ (v, −Γ x v v)`. -/
noncomputable def geodesicField (q : E × E) : E × E := (q.2, -M.Γ q.1 q.2 q.2)

end LorentzMetricC2



end SingularityLab.Geometry



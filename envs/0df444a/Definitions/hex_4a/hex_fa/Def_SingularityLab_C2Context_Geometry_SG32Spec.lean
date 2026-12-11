-- Prove2me | Definitions.hex_4a.hex_fa.Def_SingularityLab_C2Context_Geometry_SG32Spec
-- name    : SingularityLab_C2Context_Geometry_SG32Spec
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-11T02:17:53.306096+00:00
-- url     : https://prove2.me/theorems/4afa0c89-c627-5f50-8a6a-a02abfe79fc2
-- title:
--   Surface tangent geometry, null normals and null expansion
-- statement:
--   An actual local surface parameterization is read in a spacetime chart. Its differential gives tangent vectors, and the same spacetime metric defines the tangent orthonormality and null-normal conditions.
--
--   The retained null second-fundamental-form and Weingarten/expansion quantities use the source's actual differential and sign conventions. They provide the local input vocabulary for the embedded trapped-surface definition.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen source commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Geometry/SG32Spec.lean, retained declarations within lines 94–165. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; intended source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Geometry/SG32Spec.lean#L94-L165. The GitHub mirror push remains a separate publication operation. Exact definitions and the necessary proved construction helpers are supplied in this bundle. This is definition/statement context, not the full proof transfer of the mission goals.

import Mathlib
import Definitions.hex_fe.hex_ff.Def_SingularityLab_C2Context_Geometry_SG31Spec




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

namespace SG32Spec

open ContinuousLinearMap Filter Topology Set Matrix MatrixODE SG31Spec
open Minkowski (E4 ev)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- (Construction) chart reading `c ∘ σ` of the surface in the preferred chart `c` of `σ u₀`. -/
noncomputable def surfRead {d : ℕ} (σ : (Fin d → ℝ) → X) (u₀ : Fin d → ℝ) :
    (Fin d → ℝ) → E :=
  fun u => chartAt E (σ u₀) (σ u)

/-- (Construction) the actual chart metric of `c` at the base point `c(σ u₀)`. -/
noncomputable def gBase (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (u₀ : Fin d → ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (S.met (σ u₀)).g (chartAt E (σ u₀) (σ u₀))

/-- (Construction) tangent vector `∂_wσ = D(c ∘ σ)(u₀) w`. -/
noncomputable def surfTan {d : ℕ} (σ : (Fin d → ℝ) → X) (u₀ w : Fin d → ℝ) : E :=
  fderiv ℝ (surfRead (E := E) σ u₀) u₀ w

/-- (Construction) **null Weingarten vector** `∇_wℓ = Dℓ(u₀) w + Γ_c(c p)(∂_wσ, ℓ(u₀))`. -/
noncomputable def nullWeingarten (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ w : Fin d → ℝ) : E :=
  fderiv ℝ ℓ u₀ w + (S.met (σ u₀)).Γ (chartAt E (σ u₀) (σ u₀)) (surfTan σ u₀ w) (ℓ u₀)



/-- (Construction) **null second fundamental form** `χ(v,w) = g(∂_vσ, ∇_wℓ)`. -/
noncomputable def chiForm (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ v w : Fin d → ℝ) : ℝ :=
  gBase S σ u₀ (surfTan σ u₀ v) (nullWeingarten S σ ℓ u₀ w)

/-- (Construction) the matrix `χ_ab = χ(u_a, u_b)` in a parameter basis `u`. -/
noncomputable def chiMat (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun a b => chiForm S σ ℓ u₀ (u a) (u b)

/-- (Construction) null expansion `θ = tr χ` (in the basis `u`). -/
noncomputable def nullExpansion (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) : ℝ :=
  (chiMat S σ ℓ u₀ u).trace







/-- **Local spacelike codimension-two surface with a null normal** at `u₀` (all read in the chart
`c = chartAt E (σ u₀)`): `σ` stays in `c.source` near `u₀`; `c ∘ σ` is `C²` at `u₀`; `ℓ` is `C¹`
at `u₀`; spacelike immersion at `u₀`; `ℓ` null and normal to the surface on a neighbourhood of
`u₀`; `ℓ(u₀) ≠ 0`. -/
def IsNullNormalSurfaceAt (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (ℓ : (Fin d → ℝ) → E) (u₀ : Fin d → ℝ) : Prop :=
  (∀ᶠ u in 𝓝 u₀, σ u ∈ (chartAt E (σ u₀)).source) ∧
  ContDiffAt ℝ 2 (surfRead (E := E) σ u₀) u₀ ∧ ContDiffAt ℝ 1 ℓ u₀ ∧
  (∀ w : Fin d → ℝ, w ≠ 0 → 0 < gBase S σ u₀ (surfTan σ u₀ w) (surfTan σ u₀ w)) ∧
  (∀ᶠ u in 𝓝 u₀, (S.met (σ u₀)).g (surfRead σ u₀ u) (ℓ u) (ℓ u) = 0 ∧
    ∀ w : Fin d → ℝ,
      (S.met (σ u₀)).g (surfRead σ u₀ u) (ℓ u) (fderiv ℝ (surfRead (E := E) σ u₀) u w) = 0) ∧
  ℓ u₀ ≠ 0

/-- `u` is an orthonormal basis of the induced metric at `u₀`. -/
def IsOrthonormalTangent (S : LorentzSpacetimeC2 E X) {d : ℕ} (σ : (Fin d → ℝ) → X)
    (u₀ : Fin d → ℝ) (u : Fin d → Fin d → ℝ) : Prop :=
  ∀ a b, gBase S σ u₀ (surfTan σ u₀ (u a)) (surfTan σ u₀ (u b)) = if a = b then 1 else 0

















end General



section Control



























end Control

end SG32Spec

end SingularityLab.Geometry



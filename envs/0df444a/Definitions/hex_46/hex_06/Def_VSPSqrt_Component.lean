-- Prove2me | Definitions.hex_46.hex_06.Def_VSPSqrt_Component
-- name    : VSPSqrt_Component
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:36:22.206792+00:00
-- url     : https://prove2.me/theorems/4606f108-e223-53da-8daf-bdab290ea441
-- title:
--   Components $\delta^E_y\otimes\varphi\gamma_W$: center, flat fluctuation, bulk and tilted moments $\nu_j(v)$
-- statement:
--   Fix a subspace $E\subseteq\mathbb R^n$ with complement $W=E^\perp$, a point $y\in E$, and $r_E=\dim E$.
--
--   1. $w=y+iZ_E+(Y_W+iZ_W)$ is a complex vector, and $u^TMw=\sum_{i,j}u_iM_{ij}w_j$ is the bilinear (not Hermitian) form.
--   2. The **center** is
--   $$\alpha=\tfrac12\bigl(y^TG_{EE}\,y-\operatorname{tr}G_{EE}\bigr),$$
--   computed as $\frac12(y^TGy-\operatorname{tr}(GP_E))$.
--   3. The flat part is $Q_E=\tfrac12 w_E^T(G+iG')w_E$ with $w_E=y+iP_EZ$. The **flat fluctuation** is $\varepsilon=Q_E-\alpha$.
--   4. A **bulk density** on $W$ is a measurable $\varphi\ge0$ that satisfies all of:
--      - $\int\varphi\,d\gamma_W=1$, where $\gamma_W$ is the law of $P_Wg$;
--      - $\varphi\le e^\sigma$ almost everywhere;
--      - $\varphi\gamma_W$ is $\mathrm{SG}(B)$.
--   5. The **bulk term** is
--   $$V=\tfrac12 w_W^T(G+iG')w_W+v^T(G+iG')w_W,\qquad w_W=Y_W+iP_WZ .$$
--   6. The **tilted bulk moment** is $\nu_j(v)(G)=\mathbb E[V^j]$, averaged over $Y_W\sim\varphi\gamma_W$, $Z\sim\gamma_n$ and $G'\sim\mathrm{GOE}(n)$, with $G$ fixed and $v\in\mathbb C^E$.
--   7. The **component law** $\delta^E_y\otimes\varphi\gamma_W$ is the law of $y+Y_W$.
--
--   These objects carry Lemmas 4.2, 4.3 and Theorem 5.2.
--
--   **Formalization Note.**
--   - Blocks such as $G_{EE}$ are evaluated through the full matrix applied to vectors projected onto $E$ or $W$.
--   - A density on $W$ is a function on $\mathbb R^n$ used only on $W$. $\gamma_W$ is the pushforward of $\gamma_n$ under $P_W$.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 4.2, pp. 13–14 (components, center α, flat fluctuation ε, V, tilted bulk moments ν_j(v)); Section 5, Theorem 5.2, p. 16 (mixture components)

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

/-!
# Flats, bulks, the real center and the two kinds of fluctuation

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 4.1 (`Q`), Section 4.2 (components, `Q_E`, `V`, the center
`α`, the flat fluctuation `ε`, the tilted bulk moments `ν_j`, eq. (4.2)) and Section 5
(the law of a component).

Throughout, `E ⊆ ℝ^n` is the subspace of fixed coordinates (the flat) and `W = E^⊥`.
The blocks `G_{EE}`, `G_{WW}`, `G_{EW}` of a matrix are obtained by evaluating the bilinear
form of the full matrix on vectors of `E` and `W`.
-/

namespace VSPSqrt

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

/-- The complex vector `a + i b ∈ ℂ^n`. -/
def cplx {n : ℕ} (a b : Vec n) : Fin n → ℂ := fun i => (a i : ℂ) + I * (b i : ℂ)

/-- The complex matrix `G + i G'`. -/
def cMat {n : ℕ} (G G' : Mat n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (G i j : ℂ) + I * (G' i j : ℂ)

/-- The bilinear form `u^T M w` (no complex conjugation). -/
def bilin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u w : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, u i * M i j * w j

/-- The matrix of the orthogonal projection `P_E`. -/
noncomputable def projMat {n : ℕ} (E : Submodule ℝ (Vec n)) : Mat n :=
  fun i j => E.starProjection (EuclideanSpace.single j 1) i

/-- The real center `α = (y^T G_{EE} y - tr G_{EE}) / 2`, for `y ∈ E`. -/
noncomputable def center {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (G : Mat n) : ℝ :=
  ((∑ i, ∑ j, y i * G i j * y j) - (G * projMat E).trace) / 2

/-- `Q_E = ½ w_E^T (G + iG')_{EE} w_E` with `w_E = y + i Z_E` and `Z_E = P_E Z`. -/
noncomputable def flatQ {n : ℕ} (E : Submodule ℝ (Vec n)) (y Z : Vec n) (G G' : Mat n) : ℂ :=
  bilin (cMat G G') (cplx y (E.starProjection Z)) (cplx y (E.starProjection Z)) / 2

/-- The flat fluctuation `ε = Q_E - α`. -/
noncomputable def flatFluct {n : ℕ} (E : Submodule ℝ (Vec n)) (y Z : Vec n) (G G' : Mat n) :
    ℂ :=
  flatQ E y Z G G' - (center E y G : ℂ)

/-- `γ_V`, the standard Gaussian measure of the subspace `V`, as the law of `P_V Z` for
`Z ∼ γ_n` (a measure on `ℝ^n` carried by `V`). -/
noncomputable def subGauss {n : ℕ} (V : Submodule ℝ (Vec n)) : Measure (Vec n) :=
  (gaussVec n).map V.starProjection

/-- The bulk law `φ γ_W` on `W` (as a measure on `ℝ^n`). -/
noncomputable def bulkLawOn {n : ℕ} (W : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) :
    Measure (Vec n) :=
  (subGauss W).withDensity (fun x => ENNReal.ofReal (φ x))

/-- `φ` is a probability density relative to `γ_W`, bounded by `e^σ`, whose law `φ γ_W` is
`SG(B)`. -/
def IsSGDensityOn {n : ℕ} (W : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ B : ℝ) : Prop :=
  Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂(subGauss W) = 1 ∧
    (∀ᵐ x ∂(subGauss W), φ x ≤ Real.exp σ) ∧ IsSG (bulkLawOn W φ) B

/-- The bulk part
`V = ½ w_W^T (G+iG')_{WW} w_W + w_E^T (G+iG')_{EW} w_W` with `w_W = Y_W + i Z_W`
(`Y_W ∈ W`, `Z_W = P_W Z`) and `w_E = v`. -/
noncomputable def bulkV {n : ℕ} (W : Submodule ℝ (Vec n)) (v : Fin n → ℂ) (Yw Z : Vec n)
    (G G' : Mat n) : ℂ :=
  bilin (cMat G G') (cplx Yw (W.starProjection Z)) (cplx Yw (W.starProjection Z)) / 2 +
    bilin (cMat G G') v (cplx Yw (W.starProjection Z))

/-- The tilted bulk moment `ν_j(v)(G) = 𝔼[V^j | w_E = v]`: `G` is fixed and the average is
over `Y_W ∼ φ γ_W`, `Z ∼ γ_n` and `G' ∼ GOE(n)`, independent. Here `v = a + i b` with
`a, b ∈ E`. -/
noncomputable def tiltedMoment {n : ℕ} (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (j : ℕ)
    (a b : Vec n) (G : Mat n) : ℂ :=
  ∫ q, bulkV Eᗮ (cplx a b) q.1 q.2.1 G q.2.2 ^ j
    ∂((bulkLawOn Eᗮ φ).prod ((gaussVec n).prod (goe n)))

/-- The law `δ_y^E ⊗ (φ γ_{E^⊥})` of a component: the coordinates in `E` equal `y` and the
coordinates in `E^⊥` have density `φ` relative to `γ_{E^⊥}`. -/
noncomputable def componentLaw {n : ℕ} (E : Submodule ℝ (Vec n)) (y : Vec n) (φ : Vec n → ℝ) :
    Measure (Vec n) :=
  (bulkLawOn Eᗮ φ).map (fun z => y + z)

end VSPSqrt



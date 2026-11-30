-- Prove2me | Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane
-- name    : CasiniHuerta_Geometry_Hyperplane
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:14.35909+00:00
-- url     : https://prove2.me/theorems/b5555910-1b79-5957-b942-6885afc794a1
-- title:
--   Extensive mutual information and the boundary form (27) for sets in one space-like hyperplane; entropy with cutoff (29)
-- statement:
--   Identify the space-like hyperplane $t=0$ with $\mathbb R^{D-1}$ (Euclidean distance $|x-y|$).
--
--   1. The $k$-dimensional **surface measure** $\sigma$ on $\mathbb R^n$ is the $k$-dimensional Hausdorff measure with the standard normalization $\omega_k/2^k$, $\omega_k$ the volume of the unit ball of $\mathbb R^k$; on a $C^1$ hypersurface it is the area measure, and for $k = 0$ it is the counting measure.
--   2. $U\subseteq\mathbb R^n$ is a **$C^1$ domain** if $U = \{\rho<0\}$ for a $C^1$ function $\rho$ with $\nabla\rho\neq0$ on $\{\rho = 0\}$; its **outward unit normal** is $\vec\eta = \nabla\rho/|\nabla\rho|$ on $\partial U = \{\rho = 0\}$.
--   3. The **extensive mutual information** of $A, B\subseteq\mathbb R^{D-1}$ is the flux (13) with both normals equal to $e_0$, for which $J^{00}(x-y) = F(|x-y|)/|x-y|^{2(D-1)}$:
--   $$I(A,B) = \int_A dx\int_B dy\,\frac{F(|x-y|)}{|x-y|^{2(D-1)}}.$$
--   4. The **boundary form** (27) is
--   $$\int_{\partial A}d\sigma_x\int_{\partial B}d\sigma_y\,H(|x-y|)\,(\vec\eta^{\,A}_x\cdot\vec\eta^{\,B}_y)$$
--   with $\sigma$ the $(D-2)$-dimensional surface measure.
--   5. The **cutoff complement** $-A_\epsilon = \{y : \operatorname{dist}(y, A) > \epsilon\}$ and the **entropy with cutoff** (29), $S(A) = \tfrac12 I(A, -A_\epsilon)$.
--
--   **Formalization Note** Integrals are Lebesgue (Bochner) integrals; every theorem states the boundedness and separation that make its integrands integrable. The outward normal is defined through a chosen defining function $\rho$; on $\{\rho=0\}$ the normalized gradient does not depend on that choice.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 4 (PDF 4), Eq. (13); p. 5 (PDF 5), Eq. (27); p. 6 (PDF 6), Eq. (29) and Figure 2

import Mathlib

open MeasureTheory

namespace CasiniHuerta.Geometry

/-- The `k`-dimensional surface (area) measure on `ℝ^n = EuclideanSpace ℝ (Fin n)`: the
`k`-dimensional Hausdorff measure with the standard normalization `ω_k / 2^k`
(`ω_k` the volume of the unit ball of `ℝ^k`), so that it agrees with `k`-dimensional area on
`C¹` submanifolds. For `k = 0` it is the counting measure.

Formalization Note: Mathlib's `μH[k]` is the unnormalized Hausdorff measure built from `diam^k`;
the factor `ω_k / 2^k` is the usual normalization making `H^k = 𝓛^k` on `ℝ^k`. -/
noncomputable def surfaceMeasure (k n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) 1) / (2 : ENNReal) ^ k) • μH[(k : ℝ)]

/-- `U ⊆ ℝ^n` is a `C¹` domain: `U = {ρ < 0}` for a `C¹` function `ρ` whose gradient does not
vanish on `{ρ = 0}`. Then `frontier U = {ρ = 0}` is a `C¹` hypersurface and `U` lies on one side
of it. (For `n = 1` and bounded `U` these are exactly the finite unions of open intervals with
pairwise disjoint closures.) -/
def IsC1Domain {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ρ ∧ U = {x | ρ x < 0} ∧
    ∀ x, ρ x = 0 → gradient ρ x ≠ 0

open Classical in
/-- The outward unit normal `η⃗(x) = ∇ρ(x) / |∇ρ(x)|` of a `C¹` domain `U` at a boundary point `x`,
for a defining function `ρ` as in `IsC1Domain` (the normalized gradient on `{ρ = 0}` does not
depend on the choice of `ρ`). Junk value `0` if `U` is not a `C¹` domain. -/
noncomputable def outwardNormal {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : IsC1Domain U then ‖gradient h.choose x‖⁻¹ • gradient h.choose x else 0

/-- The extensive mutual information of two sets `A, B` lying in the space-like hyperplane
`t = 0 ≅ ℝ^{D-1}`, arXiv:0812.1773v2, Eq. (13), p. 4 (PDF 4), with both future unit normals
equal to `e₀`: `I(A, B) = ∫_A ∫_B J^{00}(x - y) = ∫_A dx ∫_B dy F(|x - y|) / |x - y|^{2(D-1)}`
(on `t = 0`, `J^{00}` of Eq. (15) reduces to `F(l)/l^{2(D-1)}`).

Formalization Note: Bochner integrals for Lebesgue measure; every use states the boundedness and
separation that make the integrand integrable. -/
noncomputable def hyperplaneMI (D : ℕ) (F : ℝ → ℝ) (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) :
    ℝ :=
  ∫ x in A, ∫ y in B, F (dist x y) / dist x y ^ (2 * (D - 1))

/-- The boundary double integral, arXiv:0812.1773v2, Eq. (27), p. 5 (PDF 5):
`∫_{∂A} dσ_x ∫_{∂B} dσ_y H(|x - y|) (η⃗^A_x · η⃗^B_y)`, with `η⃗^A, η⃗^B` the outward unit normals and
`σ` the `(D-2)`-dimensional surface measure of the hyperplane `ℝ^{D-1}`. -/
noncomputable def boundaryForm (D : ℕ) (H : ℝ → ℝ) (A B : Set (EuclideanSpace ℝ (Fin (D - 1)))) :
    ℝ :=
  ∫ x in frontier A, ∫ y in frontier B,
    H (dist x y) * inner ℝ (outwardNormal A x) (outwardNormal B y)
      ∂(surfaceMeasure (D - 2) (D - 1)) ∂(surfaceMeasure (D - 2) (D - 1))

/-- The cutoff complement `-A_ε`, arXiv:0812.1773v2, Eq. (29) and Figure 2, p. 6 (PDF 6): the
points of the hyperplane at distance larger than `ε` from `A`. -/
def cutoffComplement {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ε < Metric.infDist y A}

/-- The entropy with distance cutoff, arXiv:0812.1773v2, Eq. (29), p. 6:
`S(A) = (1/2) I(A, -A_ε)`, with `I` the extensive mutual information in the hyperplane. -/
noncomputable def cutoffEntropy (D : ℕ) (F : ℝ → ℝ) (A : Set (EuclideanSpace ℝ (Fin (D - 1))))
    (ε : ℝ) : ℝ :=
  (1 / 2) * hyperplaneMI D F A (cutoffComplement A ε)

end CasiniHuerta.Geometry



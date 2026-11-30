-- Prove2me | Definitions.hex_83.hex_4e.Def_CasiniHuerta_Geometry_SpatialRegion
-- name    : CasiniHuerta_Geometry_SpatialRegion
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:32:26.998564+00:00
-- url     : https://prove2.me/theorems/834e37f2-102e-5b68-b7ad-0e6980e0c312
-- title:
--   Spatial regions on space-like hypersurfaces, causal completions and the flux (13)
-- statement:
--   Space-time is $\mathbb R^{1,n}$, $D = n+1$, points written $(t, x)$ with $x\in\mathbb R^n$.
--
--   1. A **space-like graph** is a hypersurface $t = f(x)$ with $f$ of class $C^1$ and $|\nabla f| < 1$ everywhere.
--   2. A **spatial region** is $A = \{(f(x), x) : x\in U\}$ for a space-like graph $f$ and a bounded $C^1$ domain $U\subseteq\mathbb R^n$: a bounded relatively open subset with $C^1$ boundary of a space-like $C^1$ hypersurface.
--   3. Its induced volume element is $d\sigma = \sqrt{1 - |\nabla f|^2}\,d^nx$ and its future unit normal is $\eta^\mu = (1, \nabla f)/\sqrt{1-|\nabla f|^2}$.
--   4. The **causal complement** of a set $X$ is $X' = \{p : p - q \text{ is space-like for every } q\in X\}$, and the **causal completion** (the "diamond shaped" causally complete set, the domain of dependence of a spatial region) is $\hat X = X''$.
--   5. Two spatial regions are **spatially separated** if every point of the closure of one is space-like to every point of the closure of the other.
--   6. The **extensive mutual information** (13) of two spatial regions is
--   $$I(A,B) = \int_A d\sigma_x\,\eta^\mu_{A,x}\int_B d\sigma_y\,\eta^\nu_{B,y}\,J_{\mu\nu}(x-y),$$
--   with $J_{\mu\nu} = g_{\mu\alpha}g_{\nu\beta}J^{\alpha\beta}$ the bi-current (15).
--
--   These objects formalize the list of requirements (a)–(g) of Section 5.
--
--   **Formalization Note** The integral is taken over the parameter domain $U$ with Lebesgue measure; the factors $\sqrt{1-|\nabla f|^2}$ of $d\sigma$ and of $\eta$ are kept separate, as in (13).
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), pp. 2–4 (PDF 2–4), Section 2, Figure 1 and Eq. (13); pp. 12–13 (PDF 12–13), Section 5

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_b5.hex_55.Def_CasiniHuerta_Geometry_Hyperplane

open MeasureTheory

namespace CasiniHuerta.Geometry

open CasiniHuerta.Current

/-- The point `(f(x), x)` of the hypersurface `t = f(x)` in Minkowski space `ℝ^{1,n}` (time
coordinate first, index `0`). -/
def graphPoint {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Fin (n + 1) → ℝ :=
  Fin.cons (f x) (fun i => x i)

/-- `t = f(x)` is a space-like `C¹` hypersurface: `f` is `C¹` with `|∇f| < 1` everywhere. -/
def IsSpacelikeGraph {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ∀ x, ‖gradient f x‖ < 1

/-- A spatial region (a "spatial set" of arXiv:0812.1773v2, Sections 2–3, pp. 2–4): the part of a
space-like graph `t = f(x)` over a bounded `C¹` domain `U ⊆ ℝ^n`, i.e. a bounded relatively open
subset with `C¹` boundary of a space-like `C¹` hypersurface. -/
def IsSpatialRegion {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsSpacelikeGraph f ∧ IsC1Domain U ∧ Bornology.IsBounded U

/-- The subset `{(f(x), x) : x ∈ U}` of Minkowski space. -/
def regionSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Fin (n + 1) → ℝ) :=
  graphPoint f '' U

/-- Density of the induced (Riemannian) volume element of `t = f(x)` with respect to `dⁿx`:
`dσ = √(1 - |∇f|²) dⁿx`. -/
noncomputable def inducedDensity {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 - ‖gradient f x‖ ^ 2)

/-- The future-pointing unit normal of `t = f(x)` at `(f(x), x)` (upper index):
`η^μ = (1, ∇f) / √(1 - |∇f|²)`, with `η·η = -1`. -/
noncomputable def futureUnitNormal {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  (inducedDensity f x)⁻¹ • (Fin.cons 1 (fun i => gradient f x i) : Fin (n + 1) → ℝ)

/-- Causal complement `X' = {p : p - q is space-like for every q ∈ X}`. -/
def causalComplement {D : ℕ} (X : Set (Fin D → ℝ)) : Set (Fin D → ℝ) :=
  {p | ∀ q ∈ X, IsSpacelike (p - q)}

/-- The causal completion ("causally complete set", "diamond shaped set") `Â = A''` of a set,
arXiv:0812.1773v2, Section 2, pp. 2–3, Figure 1: for a spatial region `A` it is its domain of
dependence. -/
def causalCompletion {D : ℕ} (X : Set (Fin D → ℝ)) : Set (Fin D → ℝ) :=
  causalComplement (causalComplement X)

/-- Two spatial regions are spatially separated: every point of the closure of one is space-like
to every point of the closure of the other. -/
def SpatiallySeparated {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ closure (regionSet f U), ∀ q ∈ closure (regionSet g V), IsSpacelike (p - q)

/-- The extensive mutual information as a flux, arXiv:0812.1773v2, Eq. (13), p. 4 (PDF 4), in
space-time dimension `D = n + 1`:
`I(A, B) = ∫_A dσ_x η^μ_{A,x} ∫_B dσ_y η^ν_{B,y} J_{μν}(x - y)`
for `A = {(f(x), x) : x ∈ U}`, `B = {(g(y), y) : y ∈ V}`, with `η` the future unit normals,
`dσ` the induced volume elements and `J_{μν} = g_{μα} g_{νβ} J^{αβ}` the bi-current (15)
with index lowered. -/
noncomputable def fluxMI (n : ℕ) (F G : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (V : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x in U, ∫ y in V, inducedDensity f x * inducedDensity g y *
    ∑ μ, ∑ ν, futureUnitNormal f x μ * futureUnitNormal g y ν *
      (metricSign μ * metricSign ν * biCurrent (n + 1) F G (graphPoint f x - graphPoint g y) μ ν)

end CasiniHuerta.Geometry



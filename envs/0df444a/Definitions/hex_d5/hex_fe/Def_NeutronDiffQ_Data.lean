-- Prove2me | Definitions.hex_d5.hex_fe.Def_NeutronDiffQ_Data
-- name    : NeutronDiffQ_Data
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:21.226565+00:00
-- url     : https://prove2.me/theorems/d5fe0c4e-b751-5551-a97e-0c82ade52538
-- title:
--   Neutron diffusion data, $H^1_0(\Omega)$, the forms $a,b$ and the weak eigenproblem (Problem 2)
-- statement:
--   Let $\Omega=[0,1]^3$. **Problem 1 data.** The closed cube is partitioned into finitely many axis-aligned cuboidal material regions (products of three intervals, each with nonempty interior). The diffusion coefficient $D$, the absorption cross section $\Sigma_a$ and the fission term $\nu\Sigma_f$ are constant on every region, with
--   $$0<D(x),\qquad 0<\Sigma_a(x),\qquad 0\le \nu\Sigma_f(x)\qquad (x\in[0,1]^3),$$
--   and the set $\{x\in[0,1]^3:\nu\Sigma_f(x)=0\}$ has volume at most $\rho\cdot\mathrm{vol}(\Omega)$ for a constant $0\le\rho<1$. We write $D_{\min},D_{\max}$ for the minimum and maximum values of $D$ on $[0,1]^3$ (attained, as $D$ takes finitely many values), $\Sigma_{a,\min},\Sigma_{a,\max},\nu\Sigma_{f,\max}$ likewise (bounds (21)), and
--   $$\gamma=\sqrt{D_{\min}/D_{\max}}.$$
--
--   **Sobolev space.** $H^1_0(\Omega)$ is the closure of $C_c^\infty(\Omega)$ in $H^1(\Omega)$ with the norm $\|f\|_{H^1}=(\|f\|_{L^2}^2+\|\nabla f\|_{L^2}^2)^{1/2}$ (Definition 2), derivatives being weak derivatives.
--
--   **Weak form (9)-(11).** For $\phi,\psi\in H^1_0(\Omega)$,
--   $$a(\phi,\psi)=\int_\Omega\big(D\,\nabla\phi\cdot\nabla\psi+\Sigma_a\,\phi\psi\big)\,dx,\qquad b(\phi,\psi)=\int_\Omega \nu\Sigma_f\,\phi\psi\,dx .$$
--   $(\lambda,\phi)$ is an eigenpair of Problem 2 if $\phi\in H^1_0(\Omega)$, $\phi\neq0$ and $a(\phi,\psi)=\lambda\,b(\phi,\psi)$ for all $\psi\in H^1_0(\Omega)$; $\lambda_{\min}$ is the least such $\lambda$ and $k_{\max}=1/\lambda_{\min}$ answers Problem 1.
--
--   These objects are shared by every statement of the mission.
--
--   **Formalization Note** $H^1_0$ is the published `HunterPDE.Regularity.MemW0 1 2` on the open cube $(0,1)^3$ (Definition 2 needs an open set; the closed and open cube differ by a null set). "$\phi\neq 0$" means $\phi$ is not a.e. zero on $\Omega$, since elements of $H^1_0$ are functions up to null sets. The coefficient values outside $[0,1]^3$ play no role.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Problem 1, p. 3; (21), p. 10; Definition 2, p. 8; (9)-(11) and Problem 2, p. 9; Lemma 6, p. 17

import Mathlib
import Definitions.hex_0f.hex_c3.Def_HunterPDE_Regularity_Sobolev

open MeasureTheory
open scoped ENNReal

/-!
Childs, Johnston, Kiedrowski, Vempati, Yu, *Quantum Algorithms for Heterogeneous PDEs: The Neutron
Diffusion Eigenvalue Problem*, arXiv:2604.05098v2.

* the unit cube `Ω = [0,1]³` (Problem 1, p. 3), as the open cube `(0,1)³` where Sobolev spaces are
  taken (Definition 2, p. 8) and as the closed cube where the coefficients are given;
* the piecewise-constant coefficient data `D, Σa, νΣf` of Problem 1 (p. 3) with the bounds (21)
  (p. 10) and the constant `γ = √(Dmin/Dmax)` (Lemma 6, p. 17);
* `H¹₀(Ω)` (the published `HunterPDE.Regularity.MemW0 1 2`), the bilinear forms `a, b` (9)-(10) and
  the weak eigenproblem (Problem 2, p. 9).
-/

namespace NeutronDiffQ

/-- The open unit cube `(0,1)^d ⊆ ℝ^d`. -/
def openUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 < x i ∧ x i < 1}

/-- The closed unit cube `[0,1]^d ⊆ ℝ^d`. -/
def closedUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Points of `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `Ω = (0,1)³`, the open cube on which `H¹(Ω)`, `H¹₀(Ω)` and all integrals are taken
(Definition 2 requires an open set; `[0,1]³` and `(0,1)³` differ by a null set). -/
def Omega : Set E3 := openUnitCube 3

/-- The closed cube `[0,1]³` of Problem 1, on which the coefficients are given. -/
def closedCube : Set E3 := closedUnitCube 3

/-- An axis-aligned cuboid with nonempty interior: a product `I₀ × I₁ × I₂` of intervals
(order-connected subsets of `ℝ`, open, closed or half-open), each with nonempty interior. -/
def IsCuboid (B : Set E3) : Prop :=
  ∃ I : Fin 3 → Set ℝ, (∀ i, (I i).OrdConnected ∧ (interior (I i)).Nonempty) ∧
    B = {x | ∀ i, x i ∈ I i}

/-- **Problem 1 data** (arXiv:2604.05098v2, Problem 1, p. 3, and (21), p. 10).

The closed cube `[0,1]³` is partitioned into finitely many (`z`) axis-aligned cuboidal material
regions. The diffusion coefficient `D`, the absorption cross section `Σa` and the fission term
`νΣf` are constant on each region, with `D > 0`, `Σa > 0`, `νΣf ≥ 0` on `[0,1]³`. The set where
`νΣf = 0` has volume at most `ρ · vol(Ω)` for a constant `0 ≤ ρ < 1`. The values of the functions
outside `[0,1]³` play no role. -/
structure NeutronData where
  /-- number of material regions -/
  z : ℕ
  /-- the material regions -/
  region : Fin z → Set E3
  region_cuboid : ∀ r, IsCuboid (region r)
  region_disjoint : Pairwise fun r s => Disjoint (region r) (region s)
  region_cover : (⋃ r, region r) = closedCube
  /-- diffusion coefficient `D` -/
  D : E3 → ℝ
  /-- absorption cross section `Σa` -/
  Sa : E3 → ℝ
  /-- fission term `νΣf` -/
  nuSf : E3 → ℝ
  D_const : ∀ r, ∀ x ∈ region r, ∀ y ∈ region r, D x = D y
  Sa_const : ∀ r, ∀ x ∈ region r, ∀ y ∈ region r, Sa x = Sa y
  nuSf_const : ∀ r, ∀ x ∈ region r, ∀ y ∈ region r, nuSf x = nuSf y
  D_pos : ∀ x ∈ closedCube, 0 < D x
  Sa_pos : ∀ x ∈ closedCube, 0 < Sa x
  nuSf_nonneg : ∀ x ∈ closedCube, 0 ≤ nuSf x
  /-- the constant `ρ` bounding the volume of the zero-fission set -/
  rho : ℝ
  rho_nonneg : 0 ≤ rho
  rho_lt_one : rho < 1
  zero_fission_volume :
    volume {x | x ∈ closedCube ∧ nuSf x = 0} ≤ ENNReal.ofReal rho * volume closedCube

namespace NeutronData

variable (data : NeutronData)

/-- `Dmin`, the minimum value of `D` on `[0,1]³` (attained: `D` takes finitely many values). -/
noncomputable def Dmin : ℝ := sInf (data.D '' closedCube)
/-- `Dmax`, the maximum value of `D` on `[0,1]³`. -/
noncomputable def Dmax : ℝ := sSup (data.D '' closedCube)
/-- `Σa,min`. -/
noncomputable def SaMin : ℝ := sInf (data.Sa '' closedCube)
/-- `Σa,max`. -/
noncomputable def SaMax : ℝ := sSup (data.Sa '' closedCube)
/-- `νΣf,max`. -/
noncomputable def nuSfMax : ℝ := sSup (data.nuSf '' closedCube)

/-- `γ = √(Dmin/Dmax)` (Lemma 6, p. 17: "Henceforth we take `γ = √(Dmin/Dmax)`"). -/
noncomputable def gamma : ℝ := Real.sqrt (data.Dmin / data.Dmax)

end NeutronData

/-- `f ∈ H¹₀(Ω)`: the closure of `C_c^∞(Ω)` in `H¹(Ω) = W^{1,2}(Ω)` (p. 8), via the published
`HunterPDE.Regularity.MemW0`. -/
def H10 (f : E3 → ℝ) : Prop := HunterPDE.Regularity.MemW0 1 2 Omega f

/-- The weak partial derivative `∂ᵢ f` on `Ω` (a chosen representative). -/
noncomputable def wpartial (i : Fin 3) (f : E3 → ℝ) : E3 → ℝ :=
  HunterPDE.Shared.weakDeriv Omega (Pi.single i 1 : Fin 3 → ℕ) f

/-- `∇f · ∇g` with weak gradients on `Ω`. -/
noncomputable def gradDot (f g : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i : Fin 3, wpartial i f x * wpartial i g x

/-- The bilinear form (9): `a(ϕ, ψ) = ∫_Ω (D ∇ϕ·∇ψ + Σa ϕ ψ) dx`. -/
noncomputable def aForm (data : NeutronData) (f g : E3 → ℝ) : ℝ :=
  ∫ x in Omega, (data.D x * gradDot f g x + data.Sa x * f x * g x)

/-- The bilinear form (10): `b(ϕ, ψ) = ∫_Ω νΣf ϕ ψ dx`. -/
noncomputable def bForm (data : NeutronData) (f g : E3 → ℝ) : ℝ :=
  ∫ x in Omega, data.nuSf x * f x * g x

/-- **Problem 2** (p. 9): `(λ, ϕ)` is an eigenvalue-eigenfunction pair of the weak problem if
`ϕ ∈ H¹₀(Ω)`, `ϕ ≠ 0` (as an element of `H¹₀(Ω)`, i.e. not a.e. zero on `Ω`) and
`a(ϕ, ψ) = λ b(ϕ, ψ)` for all `ψ ∈ H¹₀(Ω)`. -/
def IsWeakEigenpair (data : NeutronData) (lam : ℝ) (ϕ : E3 → ℝ) : Prop :=
  H10 ϕ ∧ ¬ (ϕ =ᵐ[volume.restrict Omega] 0) ∧
    ∀ ψ, H10 ψ → aForm data ϕ ψ = lam * bForm data ϕ ψ

/-- The eigenvalues of Problem 2. `λmin` is the least element of this set. -/
def weakEigenvalues (data : NeutronData) : Set ℝ := {lam | ∃ ϕ, IsWeakEigenpair data lam ϕ}

end NeutronDiffQ



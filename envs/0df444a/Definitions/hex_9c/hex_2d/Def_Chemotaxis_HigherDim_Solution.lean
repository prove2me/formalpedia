-- Prove2me | Definitions.hex_9c.hex_2d.Def_Chemotaxis_HigherDim_Solution
-- name    : Chemotaxis_HigherDim_Solution
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:51.685932+00:00
-- url     : https://prove2.me/theorems/9c2d9c31-eaf5-5820-9a75-233b23b370b0
-- title:
--   Parameters, differential expressions, and classical solutions for a parabolic–elliptic chemotaxis system
-- statement:
--   The system parameters are real. The chemotactic sensitivity is $\chi>0$, the density exponent in the chemotactic flux satisfies $0<m<1$, and the logistic damping exponent is $\alpha>0$. The sensitivity decay exponent is $\beta\ge 0$, and the signal production exponent is $\gamma>0$. The signal decay and production rates are $\mu>0$ and $\nu>0$, respectively, and the logistic growth and damping rates are $a\ge 0$ and $b\ge 0$, respectively.
--
--   For a vector field $F$ on $\mathbb R^n$, the divergence is the trace $\operatorname{div}F(x)=\sum_{i=1}^n(DF(x)e_i)_i$, where $e_i$ denotes the $i$th standard basis vector. The weighted signal field is $(1+v)^{-\beta}\nabla v$. An auxiliary scalar expression is obtained from the divergence of this field by replacing $\Delta v$ with $\mu v-\nu u^\gamma$.
--   $$
--   (1+v)^{-\beta}(\mu v-\nu u^\gamma)-\beta(1+v)^{-\beta-1}|\nabla v|^2.
--   $$
--
--   Given $\Omega\subseteq\mathbb R^n$ and a real-valued function $\phi$ on $\mathbb R^n$ specifying the Neumann condition, a classical signal for a density $u$ is a function $v$ that is twice continuously differentiable on $\overline\Omega$, satisfies the homogeneous Neumann condition relative to $\phi$, and obeys $0=\Delta v-\mu v+\nu u^\gamma$ at every $x\in\Omega$.
--
--   A positive classical solution on $[0,T)$ with initial density $u_0$ has $u$ continuous on $[0,T)\times\overline\Omega$ and $u(0,x)=u_0(x)$ for every $x\in\overline\Omega$. For every $t\in[0,T)$ and every $x\in\overline\Omega$, one has $u(t,x)>0$. For every $t\in(0,T)$, the spatial profile $u(t,\cdot)$ is twice continuously differentiable on $\overline\Omega$ and satisfies the homogeneous Neumann condition relative to $\phi$. For each such $t$ and every $x\in\overline\Omega$, the function $s\mapsto u(s,x)$ is differentiable at $t$, and $\partial_t u$ is jointly continuous on $(0,T)\times\overline\Omega$. For every $t\in(0,T)$, $v(t,\cdot)$ is a classical signal for $u(t,\cdot)$ in the sense specified above. For every $t\in(0,T)$ and every $x\in\Omega$, the density satisfies
--   $$
--   \partial_t u=\Delta u-\chi\,\operatorname{div}\!\left(u^m(1+v)^{-\beta}\nabla v\right)+u(a-bu^\alpha).
--   $$
--   The solution data also include four unrestricted real quantities with no required relation to the system parameters.
--
--   These definitions specify the admissible parameter range and the pointwise classical solution class for the coupled density and signal equations. The auxiliary scalar expression gives the form of the weighted signal divergence after substitution from the elliptic equation, while the density equation uses the divergence of the full chemotactic flux.
-- source:
--   Chemotaxis/HigherDim/Solution.lean, lines 22-96, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
/-- The parameters of the chemotaxis system and their sign conditions. -/
structure Parameters where
  /-- The chemotactic sensitivity. -/
  χ : ℝ
  /-- The exponent of the density in the chemotactic flux. -/
  m : ℝ
  /-- The exponent of the logistic damping. -/
  α : ℝ
  /-- The decay exponent of the sensitivity function. -/
  β : ℝ
  /-- The exponent of the density in the signal production. -/
  γ : ℝ
  /-- The decay rate of the signal. -/
  μ : ℝ
  /-- The production rate of the signal. -/
  ν : ℝ
  /-- The logistic growth rate. -/
  a : ℝ
  /-- The logistic damping rate. -/
  b : ℝ
  χ_pos : 0 < χ
  m_pos : 0 < m
  m_lt_one : m < 1
  α_pos : 0 < α
  β_nonneg : 0 ≤ β
  γ_pos : 0 < γ
  μ_pos : 0 < μ
  ν_pos : 0 < ν
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
variable {n : ℕ}
/-- The divergence of a vector field on Euclidean space. -/
noncomputable def divergence (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) i
/-- The field `(1+v)^(-β) ∇v`. -/
noncomputable def signalField (P : Parameters) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 + v x) ^ (-P.β) • gradient v x
/-- The divergence of `(1+v)^(-β) ∇v`, with `Δv` replaced by `μ v - ν u^γ`. -/
noncomputable def signalDivergence (P : Parameters) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + v x) ^ (-P.β) * (P.μ * v x - P.ν * u x ^ P.γ)
    - P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2
/-- `v` is a classical Neumann solution of `0 = Δv - μ v + ν u^γ`. -/
structure IsSignal (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Parameters) (u v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 v (closure Ω)
  neumann : NeumannBC Ω φ v
  equation : ∀ x ∈ Ω, 0 = Δ v x - P.μ * v x + P.ν * u x ^ P.γ
/-- `(u, v)` is a positive classical solution on `[0, T)` with initial value `u₀`. -/
structure IsSolution (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (P : Parameters) (T : ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  continuousOn : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
    (Ico 0 T ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x
  pos : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 < u t x
  contDiffOn : ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω)
  differentiableAt : ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω, DifferentiableAt ℝ (fun s => u s x) t
  continuousOn_deriv : ContinuousOn
    (fun q : ℝ × EuclideanSpace ℝ (Fin n) => deriv (fun s => u s q.2) q.1)
    (Ioo 0 T ×ˢ closure Ω)
  neumann : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t)
  signal : ∀ t ∈ Ioo 0 T, IsSignal Ω φ P (u t) (v t)
  equation : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
    deriv (fun s => u s x) t = Δ (u t) x
      - P.χ * divergence (fun y => u t y ^ P.m • signalField P (v t) y) x
      + u t x * (P.a - P.b * u t x ^ P.α)
end Chemotaxis.HigherDim
end



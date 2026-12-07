-- Prove2me | Definitions.hex_07.hex_02.Def_ExactEmbezzlement_Modular
-- name    : ExactEmbezzlement_Modular
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:06.209835+00:00
-- url     : https://prove2.me/theorems/07023208-08a1-5eec-b869-a4d05a20da11
-- title:
--   Modular operator $\Delta_\psi$, conjugation $J$, $\Delta_\psi^{it}$, and the spectrum of an unbounded operator
-- statement:
--   Let $A\subseteq B(H)$ be a von Neumann algebra with a cyclic and separating vector $\xi$. The conjugate-linear operator $S_0(X\xi)=X^*\xi$ ($X\in A$) is closable; $S$ is its closure and $F=S^*$, where for conjugate-linear $S$ the adjoint is defined by $\langle Sx,y\rangle=\overline{\langle x,S^*y\rangle}$. The **modular operator** is
--   $$\Delta_\xi=FS=S^*S,$$
--   a positive self-adjoint, generally unbounded operator. The **modular conjugation** $J$ is the conjugate-linear isometry with $J^2=I$ and $S=J\Delta_\xi^{1/2}$ (polar decomposition). The **modular unitary group** $t\mapsto\Delta_\xi^{it}$ defines the modular automorphism group $\sigma^\xi_t(X)=\Delta_\xi^{it}X\Delta_\xi^{-it}$.
--
--   The **spectrum** $\sigma(T)\subseteq\mathbb C$ of a closed, possibly unbounded operator $T$ is the set of $\lambda$ for which $T-\lambda$ has no bounded everywhere-defined inverse.
--
--   **Formalization Note** Unbounded operators are represented by their graphs in $H\times H$: `sGraph` is the closure of $\{(X\xi,X^*\xi)\}$, `deltaGraph` the graph of $S^*S$, `graphSpectrum` the spectrum. $J$ is described by the predicate `IsModularConjugation` (conjugate-linear isometric involution with $S=J\Delta^{1/2}$, $\Delta^{1/2}$ the positive self-adjoint square root of $\Delta$), and $U_t=\Delta_\xi^{it}$ by `IsModularUnitaryGroup`: a strongly continuous unitary group such that, for every $x$ in the domain of $\Delta_\xi$, $t\mapsto U_tx$ continues analytically to the strip $-1\le\operatorname{Im}z\le0$ with value $\Delta_\xi x$ at $z=-i$; this characterizes $\Delta_\xi^{it}$. The theorem `modular_objects_exist` asserts existence of both.
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, pp. 22-24 (modular theory), p. 25 (spectrum)

import Mathlib

/-!
Tomita–Takesaki modular objects of a vector state (Harris, arXiv:2605.22713v2, pp. 22-24) and the
spectrum of a (possibly unbounded) operator (p. 25).

Unbounded operators are handled through their graphs, subsets of `H × H`, so that no
well-definedness or closability proof is part of a definition:

* `sGraph A ξ` is the graph of `S`, the closure of the conjugate-linear operator
  `S_0 : Xξ ↦ X^*ξ` (`X ∈ A`); it is the closure in `H × H` of `{(Xξ, X^*ξ) : X ∈ A}`.
* `antiAdjointGraph G` is the graph of the adjoint of a conjugate-linear operator with graph `G`:
  `(y, z)` belongs to it iff `⟪y, w⟫ = ⟪x, z⟫` for every `(x, w) ∈ G` (Mathlib's inner product,
  conjugate-linear in the first slot; this is `⟨Sx, y⟩ = conj ⟨x, S^* y⟩` in the paper's
  convention).
* `deltaGraph A ξ` is the graph of the modular operator `Δ_ξ := S^* S` (`= FS`, `F = S^*`).
* `graphSpectrum G` is the spectrum of the operator with graph `G`: `λ ∈ ℂ` is in the resolvent
  set iff `T − λ` maps its domain bijectively onto `H` with a bounded inverse.
* The modular conjugation `J` is described by the polar decomposition `S = J Δ^{1/2}`, and the
  unitary group `Δ^{it}` by the analytic continuation `Δ^{i z}` to `z = −i`.
-/

namespace ExactEmbezzlement

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The graph of `S = closure of S_0`, `S_0(Xξ) = X^* ξ` for `X ∈ A`. -/
def sGraph (A : Set (H →L[ℂ] H)) (ξ : H) : Set (H × H) :=
  closure {p | ∃ X ∈ A, p = (X ξ, star X ξ)}

/-- The graph of the adjoint `S^*` of a conjugate-linear operator `S` with graph `G`. -/
def antiAdjointGraph (G : Set (H × H)) : Set (H × H) :=
  {q | ∀ p ∈ G, ⟪q.1, p.2⟫_ℂ = ⟪p.1, q.2⟫_ℂ}

/-- The graph of the adjoint `T^*` of a linear operator `T` with graph `G`
(`⟪y, T x⟫ = ⟪T^* y, x⟫`). -/
def linAdjointGraph (G : Set (H × H)) : Set (H × H) :=
  {q | ∀ p ∈ G, ⟪q.1, p.2⟫_ℂ = ⟪q.2, p.1⟫_ℂ}

/-- The graph of the composition `T₂ T₁` (first `T₁`, then `T₂`), with its natural domain. -/
def graphComp (G₁ G₂ : Set (H × H)) : Set (H × H) :=
  {p | ∃ y, (p.1, y) ∈ G₁ ∧ (y, p.2) ∈ G₂}

/-- The graph of the modular operator `Δ_ξ = S^* S = F S` of `ξ` for `A` (pp. 22-23). -/
def deltaGraph (A : Set (H →L[ℂ] H)) (ξ : H) : Set (H × H) :=
  graphComp (sGraph A ξ) (antiAdjointGraph (sGraph A ξ))

/-- The spectrum `σ(T) ⊆ ℂ` of the (possibly unbounded) operator `T` with graph `G`: `λ` is
*not* in the spectrum iff there is a bounded operator `B` with `B = (T − λ)^{-1}`, i.e.
`B y ∈ dom T` and `(T − λ)(B y) = y` for every `y`, and `B((T − λ)x) = x` for `x ∈ dom T`. -/
def graphSpectrum (G : Set (H × H)) : Set ℂ :=
  {c | ¬ ∃ B : H →L[ℂ] H, (∀ y, (B y, y + c • B y) ∈ G) ∧ ∀ p ∈ G, B (p.2 - c • p.1) = p.1}

/-- `G` is the graph of a positive self-adjoint operator: single valued, equal to its own
adjoint graph, and `⟪x, T x⟫ ≥ 0` on the domain. -/
def IsPosSelfAdjointGraph (G : Set (H × H)) : Prop :=
  (∀ w, ((0 : H), w) ∈ G → w = 0) ∧ (∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 → p.2 = q.2) ∧
    linAdjointGraph G = G ∧ ∀ p ∈ G, 0 ≤ (⟪p.1, p.2⟫_ℂ).re

/-- `J` is the modular conjugation of `ξ` for `A` (p. 23): a conjugate-linear isometry with
`J² = I` and `S = J Δ_ξ^{1/2}`, where `Δ_ξ^{1/2}` is the positive self-adjoint square root of
`Δ_ξ` (its graph `G` is positive self-adjoint and `G ∘ G` is the graph of `Δ_ξ`). -/
def IsModularConjugation (A : Set (H →L[ℂ] H)) (ξ : H) (J : H → H) : Prop :=
  (∀ x y, J (x + y) = J x + J y) ∧ (∀ (c : ℂ) x, J (c • x) = conj c • J x) ∧
    (∀ x, ‖J x‖ = ‖x‖) ∧ (∀ x, J (J x) = x) ∧
    ∃ G : Set (H × H), IsPosSelfAdjointGraph G ∧ graphComp G G = deltaGraph A ξ ∧
      sGraph A ξ = {p | ∃ y, (p.1, y) ∈ G ∧ p.2 = J y}

/-- The closed strip `{z : −1 ≤ Im z ≤ 0}`. -/
def lowerStrip : Set ℂ := {z | -1 ≤ z.im ∧ z.im ≤ 0}

/-- `U t = Δ_ξ^{it}` (p. 24): `U` is a strongly continuous one-parameter group of unitaries and,
for every `x` in the domain of `Δ_ξ`, `t ↦ U t x` extends to a function continuous on the strip
`−1 ≤ Im z ≤ 0`, holomorphic in its interior, whose value at `z = −i` is `Δ_ξ x`
(`Δ^{i(−i)} = Δ`). This characterizes `Δ_ξ^{it} = exp(i t log Δ_ξ)`. -/
def IsModularUnitaryGroup (A : Set (H →L[ℂ] H)) (ξ : H) (U : ℝ → H →L[ℂ] H) : Prop :=
  (∀ t, U t ∈ unitary (H →L[ℂ] H)) ∧ U 0 = 1 ∧ (∀ s t, U (s + t) = U s * U t) ∧
    (∀ x, Continuous fun t => U t x) ∧
    ∀ p ∈ deltaGraph A ξ, ∃ F : ℂ → H, ContinuousOn F lowerStrip ∧
      DifferentiableOn ℂ F (interior lowerStrip) ∧ (∀ t : ℝ, F t = U t p.1) ∧
      F (-Complex.I) = p.2

/-- The modular automorphism group `σ^ξ_t(X) = Δ_ξ^{it} X Δ_ξ^{-it}`, for `U t = Δ_ξ^{it}`. -/
def modularAut (U : ℝ → H →L[ℂ] H) (t : ℝ) (X : H →L[ℂ] H) : H →L[ℂ] H :=
  U t * X * U (-t)

end ExactEmbezzlement



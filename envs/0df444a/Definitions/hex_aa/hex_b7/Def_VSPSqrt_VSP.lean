-- Prove2me | Definitions.hex_aa.hex_b7.Def_VSPSqrt_VSP
-- name    : VSPSqrt_VSP
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:34:59.188135+00:00
-- url     : https://prove2.me/theorems/aab72eac-2fb2-5e6d-8353-49ea60a15e62
-- title:
--   The Vector-in-Subspace problem $\mathrm{VSP}_n$ and $R_{1/3}(\mathrm{VSP}_n)$
-- statement:
--   Let $\mathbb R^n$ carry its Euclidean structure and let $S^{n-1}$ be its unit sphere. Alice's inputs are the points $x\in S^{n-1}$, and Bob's inputs are the linear subspaces $H\subseteq\mathbb R^n$. Subspaces carry the Borel $\sigma$-algebra of their orthogonal projections $P_H$ in operator norm.
--
--   A protocol $P$ run with public randomness $\omega\sim\mu$ **solves $\mathrm{VSP}_n$ with error $1/3$** if, for every $x\in S^{n-1}$ and every $H$ with $\dim H=n/2$:
--   $$x\in H\ \Rightarrow\ \mu\{\omega:P(\omega,x,H)=0\}\le\tfrac13,\qquad x\in H^\perp\ \Rightarrow\ \mu\{\omega:P(\omega,x,H)=1\}\le\tfrac13 .$$
--   Output $1$ means "$x\in H$". Inputs outside the promise are unconstrained.
--
--   The randomized communication complexity is
--   $$R_{1/3}(\mathrm{VSP}_n)=\min\{c\in\mathbb N:\ \exists\ (\Omega,\mu)\text{ a probability space and a measurable protocol }P\text{ of cost}\le c\text{ solving }\mathrm{VSP}_n\text{ with error }1/3\}.$$
--
--   This is the quantity bounded in Theorem 1.1.
--
--   **Formalization Note.**
--   - The minimum is `sInf` over $\mathbb N$, which is $0$ if no protocol exists. Raz's protocol shows that one does exist for every even $n\ge2$.
--   - Private randomness is subsumed by public randomness over an arbitrary probability space.
--   - `n / 2` is floor division, and the paper takes $n$ even.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 1, pp. 1–2 (definition of VSP_n and of R_{1/3}) and Section 2.1, p. 5 (joint Borel assumption)

import Mathlib
import Definitions.hex_dc.hex_21.Def_VSPSqrt_Protocol

/-!
# The Vector-in-Subspace problem and its randomized communication complexity

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 1 (p. 1–2): the definition of `VSP_n` and of `R_{1/3}`.
-/

namespace VSPSqrt

open MeasureTheory

/-- The Euclidean space `ℝ^n`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit sphere `S^{n-1} ⊆ ℝ^n` (as a set; Alice's inputs are its elements). -/
abbrev Sphere (n : ℕ) : Set (Vec n) := Metric.sphere (0 : Vec n) 1

/-- The Borel structure on the linear subspaces of `ℝ^n`, transported from the operator
norm topology through `H ↦ P_H`, the orthogonal projection onto `H`. -/
noncomputable instance instMeasurableSpaceSubspace (n : ℕ) :
    MeasurableSpace (Submodule ℝ (Vec n)) :=
  MeasurableSpace.comap (fun H : Submodule ℝ (Vec n) => H.starProjection)
    (borel (Vec n →L[ℝ] Vec n))

/-- The protocol `P`, run with public randomness `ω ∼ μ`, solves `VSP_n` with error at most
`1/3`: on every promised input `(x, H)` (with `dim H = n/2`, and `x ∈ H` or `x ∈ H^⊥`) it
outputs the correct answer (`true` for `x ∈ H`, `false` for `x ∈ H^⊥`) with probability at
least `2/3`. -/
def SolvesVSP {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n))) : Prop :=
  ∀ (x : Sphere n) (H : Submodule ℝ (Vec n)), Module.finrank ℝ H = n / 2 →
    ((x : Vec n) ∈ H → μ {ω | P.run ω x H = false} ≤ 1 / 3) ∧
    ((x : Vec n) ∈ Hᗮ → μ {ω | P.run ω x H = true} ≤ 1 / 3)

/-- `R_{1/3}(VSP_n)`: the least worst-case communication cost of a public-coin protocol with
measurable messages that solves `VSP_n` with error at most `1/3` on every promised input.
The public randomness ranges over an arbitrary probability space. -/
noncomputable def R13 (n : ℕ) : ℕ :=
  sInf {c : ℕ | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ P : Protocol Ω (Sphere n) (Submodule ℝ (Vec n)),
      P.IsMeasurable ∧ P.cost ≤ c ∧ SolvesVSP μ P}

end VSPSqrt



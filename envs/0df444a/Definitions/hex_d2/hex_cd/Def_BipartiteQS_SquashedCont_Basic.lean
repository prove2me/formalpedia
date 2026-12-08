-- Prove2me | Definitions.hex_d2.hex_cd.Def_BipartiteQS_SquashedCont_Basic
-- name    : BipartiteQS_SquashedCont_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:39.949886+00:00
-- url     : https://prove2.me/theorems/d2cdf222-5009-51a0-8c8a-d39774fcbadb
-- title:
--   Trace distance $\delta(\rho,\sigma)=\frac12\|\rho-\sigma\|_1$, Fannes' modulus $\mu(x)=\min\{-x\log x,\frac1e\}$, and the property As Cont Pure (Table 3.2)
-- statement:
--   All Hilbert spaces are finite-dimensional, $\mathcal H\cong\mathbb C^d$; an operator is a complex matrix indexed by a finite type $\iota$, and a bipartite operator on $\mathcal H_A\otimes\mathcal H_B$ is indexed by $A\times B$. States are density matrices (positive semidefinite, trace one). Logarithms are to base 2.
--
--   * **Trace distance** (eq. (6), p. xvi): $\delta(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1=\tfrac12\operatorname{Tr}|\rho-\sigma|$, with $|X|=\sqrt{X^\dagger X}$.
--   * **Fannes' modulus** (Lemma 0.6, p. xxi): $\mu(x)=\min\{-x\log x,\tfrac1e\}$ (so $\mu(0)=0$).
--   * A **bipartite functional** $E$ (the published `DHRUniq.BipartiteFunctional`) assigns a real number $E(\rho)$ to every operator $\rho$ on $\mathcal H_A\otimes\mathcal H_B$, for all finite $A,B$.
--   * **As Cont Pure** (Table 3.2, p. 103: "There is $c,c'\ge0$ s.th. for all $\rho,\sigma=|\psi\rangle\langle\psi|$ with $\delta(\rho,\sigma)\le\epsilon$, $|E(\rho)-E(\sigma)|\le c\epsilon\log d+c'$"). Here: there are a constant $c\ge0$ and a function $c'(\epsilon)\ge0$, nondecreasing, with $c'(\epsilon)\to0$ as $\epsilon\to0^+$, such that for all finite $A,B$, every state $\rho$ on $\mathcal H_A\otimes\mathcal H_B$, every unit vector $\psi$ and every $\epsilon$ with $\delta(\rho,|\psi\rangle\langle\psi|)\le\epsilon$,
--   $$|E(\rho)-E(|\psi\rangle\langle\psi|)|\le c\,\epsilon\log d+c'(\epsilon),\qquad d=\dim(\mathcal H_A\otimes\mathcal H_B)=|A|\,|B|.$$
--   $c$ and $c'$ do not depend on $A$, $B$.
--   * **Squashed entanglement as a functional**: $E_{sq}$ (Definition 4.1, published `Dependency50.P19.squashed`, the infimum of $\tfrac12 I(A;B|E)$ over all extensions of finite, unbounded dimension) viewed as a bipartite functional.
--
--   **Formalization Note** `traceDist ρ σ = traceNorm (ρ − σ) / 2` with the published full trace norm. `fannesMu` uses `Real.logb 2`. In `IsAsContPure` the dimension $d$ of Table 3.2 is read as $\dim\mathcal H_A\otimes\mathcal H_B$ and the constant $c'$ as a vanishing modulus $c'(\epsilon)$ (the proof of Proposition 4.13 produces "$\delta\log d$, for some $\delta\equiv\delta(\epsilon)$"); monotonicity of $c'$ makes the property imply the printed one with the constant $c'(1)$, because every trace distance is at most 1. Local index types live in `Type` (every $\mathbb C^d$ is $\mathbb C^{\mathrm{Fin}\,d}$).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, eq. (6), p. xvi; Lemma 0.6, p. xxi; Table 3.2, p. 103; Definition 4.1, p. 131

import Mathlib
import Definitions.hex_0f.hex_55.Def_QAlgorithms_Papers_Independent_Dependency50_P19
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional

/-!
# Trace distance, Fannes' modulus μ and the property *As Cont Pure*

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1: eq. (6), p. xvi (trace distance); Lemma 0.6, p. xxi (μ);
Table 3.2, p. 103 (As Cont Pure).

Conventions (thesis, pp. x, xviii): Hilbert spaces are `ℂ^d`, modelled as `Matrix ι ι ℂ` for a
finite type `ι`; a bipartite operator on `H_A ⊗ H_B` is indexed by `A × B`. Logarithms are to
base 2. States are density matrices (`QAlgorithms.IsDensityMatrix`: positive semidefinite, trace
one). The von Neumann entropy is the published `QAlgorithms.vnEntropy` (bits), the binary entropy
the published `QAlgorithms.binEntropy2` (bits), the full trace norm `‖X‖₁ = Tr √(X†X)` the
published `QAlgorithms.traceNorm`, `|ψ⟩⟨ψ|` the published `QAlgorithms.pureDensity`, and the
squashed entanglement `E_sq` (Definition 4.1) the published
`QAlgorithms.Papers.Independent.Dependency50.P19.squashed`. A real functional on bipartite states
of all finite dimensions is the published `DHRUniq.BipartiteFunctional`.
-/

namespace BipartiteQS.SquashedCont

open Filter Topology
open QAlgorithms

noncomputable section

/-- Eq. (6), p. xvi: the trace distance `δ(ρ, σ) = ½ ‖ρ − σ‖₁ = ½ Tr |ρ − σ|`. -/
def traceDist {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- Lemma 0.6, p. xxi: Fannes' modulus `μ(x) := min{−x log x, 1/e}`, with `log` to base 2
(p. xviii). At `x = 0` it is `0` (`Real.logb 2 0 = 0`). -/
def fannesMu (x : ℝ) : ℝ :=
  min (-x * Real.logb 2 x) (1 / Real.exp 1)

/-- Table 3.2, p. 103, *As Cont Pure* (asymptotically continuous near pure states):
"There is `c, c′ ≥ 0` s.th. for all `ρ, σ = |ψ⟩⟨ψ|` with `δ(ρ, σ) ≤ ε`,
`|E(ρ) − E(σ)| ≤ c ε log d + c′`."

Reading (recorded in the theorem items): `c ≥ 0` is a constant, and `c′ = c′(ε) ≥ 0` is a
nondecreasing modulus with `c′(ε) → 0` as `ε → 0⁺`, the same for every dimension; `d` is the
dimension `dim H_A ⊗ H_B = |A| · |B|` of the state space. Both constants are chosen before the
dimensions (uniform in `A`, `B`). Monotonicity of `c′` makes this imply the literal form with a
constant `c′(1)` (every trace distance is at most `1`). -/
def IsAsContPure (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ c' : ℝ → ℝ, (∀ x, 0 ≤ c' x) ∧ Monotone c' ∧
    Tendsto c' (𝓝[>] 0) (𝓝 0) ∧
    ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ : Matrix (A × B) (A × B) ℂ) (ψ : EuclideanSpace ℂ (A × B)) (ε : ℝ),
      IsDensityMatrix ρ → ‖ψ‖ = 1 → traceDist ρ (pureDensity ψ) ≤ ε →
      |E ρ - E (pureDensity ψ)| ≤
        c * ε * Real.logb 2 (Fintype.card (A × B) : ℝ) + c' ε

/-- The squashed entanglement `E_sq` (Definition 4.1, p. 131; published
`Dependency50.P19.squashed`) as a functional on all bipartite state spaces. -/
def squashedFunctional : DHRUniq.BipartiteFunctional :=
  fun _ _ _ _ _ _ ρ => QAlgorithms.Papers.Independent.Dependency50.P19.squashed ρ

/-! ### Sanity checks -/

example : fannesMu 0 = 0 := by simp [fannesMu, (Real.exp_pos 1).le]

example {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : traceDist ρ ρ = 0 := by
  simp [traceDist, traceNorm]

end

end BipartiteQS.SquashedCont



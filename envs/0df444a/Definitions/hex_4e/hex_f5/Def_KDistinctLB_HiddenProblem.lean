-- Prove2me | Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
-- name    : KDistinctLB_HiddenProblem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:51.685166+00:00
-- url     : https://prove2.me/theorems/4ef5394d-508e-5ced-9d10-d1aae736f5d8
-- title:
--   Hidden computational problems, transfer operators $\Upsilon,\Upsilon_\mu$, success probability and anti-concentration
-- statement:
--   1. **Hidden computational problem** (Definition 3.3). A collection $M$ of types, a family of inputs $(\mu,y)\in M\times\mathbb Z_q^n$ with probabilities $p_{\mu,y}$, a set $R$ of responses and, for every type $\mu$, the correct answers $R_\mu\subseteq R$. The register $\mathcal Y$ has the inputs as orthonormal basis $|\mu,y\rangle$. Write $p_\mu=\sum_{y}p_{\mu,y}$ and $p'_{\mu,y}=p_{\mu,y}/p_\mu$ (Eq. (3.24)).
--   2. **Transfer operators** (Definition 3.4): $\Upsilon:\mathcal X\to\mathcal Y$, $q^{-n/2}|x\rangle\mapsto\sum_{(\mu,y):y=x}\sqrt{p_{\mu,y}}\,|\mu,y\rangle$, and $\Upsilon_\mu:\mathcal X\to\mathcal Y_\mu$, $q^{-n/2}|x\rangle\mapsto\sqrt{p'_{\mu,x}}\,|\mu,x\rangle$.
--   3. **Oracles on $\mathcal Y$** (Eqs. (3.22)–(3.23)): $O_{i,c}|\mu,y\rangle=\omega_q^{cy_i}|\mu,y\rangle$ and the combined oracle $O$ on $\mathcal Y\otimes\mathcal A$; the algorithm (3.11) can be run on $\mathcal Y\otimes\mathcal A$ from any initial state, e.g. $\sum\sqrt{p_{\mu,y}}|\mu,y\rangle|0\rangle$ or $\sum_{y}\sqrt{p'_{\mu,y}}|\mu,y\rangle|0\rangle$ (Proposition 3.6).
--   4. **Success probability** (Eq. (3.21)): $\sum_{(\mu,y)}p_{\mu,y}\sum_{\rho\in R_\mu}\|\Pi_\rho\psi'_{y,T}\|^2$.
--   5. $M_\rho$ is the orthogonal projector onto the span of the $|\mu,y\rangle$ with $\rho\in R_\mu$, and $\Pi=\sum_\rho M_\rho\otimes\Pi_\rho$ (Eq. (3.31)).
--   6. **Anti-concentration** (Definitions 3.8–3.9): a vector $\phi$ of $\mathcal Y$ (or of $\mathcal Y\otimes\mathcal A$) is $\gamma$-anti-concentrated if $\|M_\rho\phi\|\le\gamma\|\phi\|$ for every $\rho$ (with $M_\rho\otimes I$ on $\mathcal Y\otimes\mathcal A$); a subspace is $\gamma$-anti-concentrated if all its vectors are; $\psi\in\mathcal Y\otimes\mathcal A$ is strongly $\gamma$-anti-concentrated if $\psi\in\mathcal H\otimes\mathcal A$ for a $\gamma$-anti-concentrated subspace $\mathcal H$.
--
--   These objects carry the algorithm's uniform states into the problem's input distribution and turn small success probability into a geometric statement.
--
--   **Formalization Note** The inputs are a finite family indexed by a type $I$ (input $j$ has type `typ j`, string `str j` and probability `prob j`), so $\mathcal Y=\mathbb C^I$; a set of inputs is an injective family. Validity of the distribution (`IsDistribution`) and positivity of all $p_\mu$ (`TypesPos`) are separate predicates, assumed by the statements that use them. Anti-concentration is defined for every real $\gamma$; the paper restricts to $0<\gamma<1$.
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, pp. 14–17, Definition 3.3, Eqs. (3.21)–(3.24), Definition 3.4, Eq. (3.31), Definitions 3.8, 3.9

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel

/-!
# Hidden computational problems, transfer operators and anti-concentration
(Belovs, Sections 3.4–3.5)

A. Belovs, *Tight Quantum Lower Bound for k-Distinctness*, arXiv:2604.05133v2,
Definition 3.3 (p. 14), Eqs. (3.21)–(3.24) (p. 15), Definition 3.4 (p. 15, Eqs. (3.25)–(3.27)),
Proposition 3.6 / Eq. (3.11) (p. 16), `M_ρ` and Eq. (3.31) (p. 16),
Definitions 3.8 and 3.9 (pp. 16–17).

Conventions.
* A hidden computational problem has types `μ ∈ M`, responses `R`, correct answers
  `R_μ = {ρ : correct μ ρ}` and a finite family of inputs `(μ, y)` indexed by a finite type `I`
  (`typ j = μ`, `str j = y`), carrying probabilities `p_{μ,y} = prob j`.  The register `Y` is
  `ℂ^I` with standard basis `|μ, y⟩_Y = |j⟩`.
* Anti-concentration is defined for every real `γ` (the paper restricts to `0 < γ < 1`).
-/

noncomputable section

open scoped Kronecker
open Classical

namespace KDistinctLB

/-- A hidden computational problem (Definition 3.3): types `M`, inputs indexed by `I`
(input `j` is the pair `(typ j, str j) ∈ M × ℤ_q^n`), a probability `prob j = p_{μ,y}` on the
inputs, responses `R` and the correct answers `correct μ ρ ⇔ ρ ∈ R_μ`. -/
structure HiddenProblem (n q : ℕ) (M I R : Type*) where
  typ : I → M
  str : I → Inp n q
  prob : I → ℝ
  correct : M → R → Prop

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

namespace HiddenProblem

variable (P : HiddenProblem n q M I R)

/-- `p` is a probability distribution on the inputs. -/
def IsDistribution : Prop := (∀ j, 0 ≤ P.prob j) ∧ ∑ j, P.prob j = 1

/-- `p_μ = Σ_{y ∈ Y_μ} p_{μ,y}` (Eq. (3.24)). -/
def typeProb (μ : M) : ℝ := ∑ j, if P.typ j = μ then P.prob j else 0

/-- All types have positive probability, `p_μ > 0` (assumed below Eq. (3.24)). -/
def TypesPos : Prop := ∀ μ, 0 < P.typeProb μ

/-- The transfer operator `Υ : X → Y`, `q^{-n/2}|x⟩ ↦ Σ_{(μ,y) ∈ Y, y = x} √p_{μ,y} |μ,y⟩`
(Eq. (3.25)), as a matrix. -/
def Ups : Matrix I (Inp n q) ℂ :=
  fun j x => if P.str j = x then ((Real.sqrt ((q : ℝ) ^ n * P.prob j) : ℝ) : ℂ) else 0

/-- The transfer operator `Υ_μ : X → Y_μ ⊆ Y`, `q^{-n/2}|x⟩ ↦ √p'_{μ,x} |μ,x⟩`
with `p'_{μ,y} = p_{μ,y}/p_μ` (Eqs. (3.24), (3.26)). -/
def UpsT (μ : M) : Matrix I (Inp n q) ℂ :=
  fun j x => if P.typ j = μ ∧ P.str j = x then
    ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0

/-- `O_{i,c} : Y → Y, |μ,y⟩ ↦ ω_q^{c y_i}|μ,y⟩` (Eq. (3.23)). -/
def oracleY (i : Fin n) (c : ZMod q) : Matrix I I ℂ :=
  Matrix.diagonal fun j => zeta q (c * P.str j i)

/-- The combined input oracle `O` on `Y ⊗ A`, `|μ,y⟩|i⟩|c⟩ ↦ ω_q^{c y_i}|μ,y⟩|i⟩|c⟩`
(Eq. (3.22)), identity on `W`. -/
def combOracleY : Matrix (I × Reg n q W) (I × Reg n q W) ℂ :=
  Matrix.diagonal fun p => zeta q (p.2.1.2 * P.str p.1 p.2.1.1)

/-- The states of the algorithm (3.11) on `Y ⊗ A` started from `φ₀`: `φ₀`, then
`φ_{t+1} = O (I_Y ⊗ U_t) φ_t` (state after the `t`-th query). -/
def runY (A : QueryAlg n q W R) (φ₀ : EuclideanSpace ℂ (I × Reg n q W)) :
    ℕ → EuclideanSpace ℂ (I × Reg n q W)
  | 0 => φ₀
  | t + 1 => app (P.combOracleY (W := W))
      (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (runY A φ₀ t))

/-- The state `(I_Y ⊗ U_t) φ_t` of (3.11) before the `(t+1)`-st query. -/
def runY' (A : QueryAlg n q W R) (φ₀ : EuclideanSpace ℂ (I × Reg n q W)) (t : ℕ) :
    EuclideanSpace ℂ (I × Reg n q W) :=
  app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (P.runY A φ₀ t)

/-- The initial state `Σ_{(μ,y) ∈ Y} √p_{μ,y} |μ,y⟩_Y |0⟩_A` (Proposition 3.6). -/
def initY (A : QueryAlg n q W R) : EuclideanSpace ℂ (I × Reg n q W) :=
  WithLp.toLp 2 fun p => ((Real.sqrt (P.prob p.1) : ℝ) : ℂ) * A.init p.2

/-- The initial state `Σ_{y ∈ Y_μ} √p'_{μ,y} |μ,y⟩_Y |0⟩_A` (Proposition 3.6). -/
def initYT (A : QueryAlg n q W R) (μ : M) : EuclideanSpace ℂ (I × Reg n q W) :=
  WithLp.toLp 2 fun p => if P.typ p.1 = μ then
    ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) * A.init p.2 else 0

/-- The orthogonal projector `M_ρ : Y → Y` onto the span of `|μ,y⟩` with `ρ ∈ R_μ`. -/
def Mrho (ρ : R) : Matrix I I ℂ :=
  Matrix.diagonal fun j => if P.correct (P.typ j) ρ then 1 else 0

/-- `Π = Σ_{ρ ∈ R} M_ρ ⊗ Π_ρ` on `Y ⊗ A` (Eq. (3.31)) for a measurement `{Π_ρ}` on `A`. -/
def PiOp (Pm : R → Matrix (Reg n q W) (Reg n q W) ℂ) :
    Matrix (I × Reg n q W) (I × Reg n q W) ℂ :=
  ∑ ρ, P.Mrho ρ ⊗ₖ Pm ρ

/-- The average-case total success probability (Eq. (3.21)) of an algorithm making `T`
queries: `Σ_{(μ,y) ∈ Y} p_{μ,y} Σ_{ρ ∈ R_μ} ‖Π_ρ ψ'_{y,T}‖²`. -/
def successProb (A : QueryAlg n q W R) (T : ℕ) : ℝ :=
  ∑ j, P.prob j * ∑ ρ, if P.correct (P.typ j) ρ then ‖app (A.meas ρ) (A.st' (P.str j) T)‖ ^ 2
    else 0

/-- A vector `ϕ ∈ Y` is `γ`-anti-concentrated: `‖M_ρ ϕ‖ ≤ γ ‖ϕ‖` for all `ρ` (Definition 3.8). -/
def IsAC (γ : ℝ) (v : EuclideanSpace ℂ I) : Prop :=
  ∀ ρ, ‖app (P.Mrho ρ) v‖ ≤ γ * ‖v‖

/-- A vector `ϕ ∈ Y ⊗ ℂ^α` is `γ`-anti-concentrated: `‖(M_ρ ⊗ I)ϕ‖ ≤ γ ‖ϕ‖` for all `ρ`
(Definition 3.8). -/
def IsACA {α : Type*} [Fintype α] [DecidableEq α] (γ : ℝ) (v : EuclideanSpace ℂ (I × α)) : Prop :=
  ∀ ρ, ‖app (liftA (P.Mrho ρ)) v‖ ≤ γ * ‖v‖

/-- A subspace `H ⊆ Y` is `γ`-anti-concentrated if all its vectors are (Definition 3.8). -/
def IsACSub (γ : ℝ) (H : Submodule ℂ (EuclideanSpace ℂ I)) : Prop :=
  ∀ v ∈ H, P.IsAC γ v

/-- `ψ ∈ Y ⊗ ℂ^α` is strongly `γ`-anti-concentrated: `ψ ∈ H ⊗ ℂ^α` for a `γ`-anti-concentrated
subspace `H ⊆ Y` (Definition 3.9). -/
def IsStronglyAC {α : Type*} (γ : ℝ) (ψ : EuclideanSpace ℂ (I × α)) : Prop :=
  ∃ H : Submodule ℂ (EuclideanSpace ℂ I), P.IsACSub γ H ∧ InTensor H ψ

end HiddenProblem

end KDistinctLB



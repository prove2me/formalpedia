-- Prove2me | Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
-- name    : RobustTrust_Alignment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:28.77648+00:00
-- url     : https://prove2.me/theorems/898d92e0-f1e7-5933-b1a9-97d59ee31102
-- title:
--   V₀, the value of advice ΔV, minimal viable alignment MVA(τ) (Definition 3), rank R(τ) (6), and the matrix forms MVA(Π), G(B), Λ(Π) (13)–(17)
-- statement:
--   $V_0=U(\mu_0)$ is the agent's value without the adviser and $\Delta V=V^*-V_0$. $\beta$ is uninformative if the constant $\mu_0$ is a version of $P_\beta(\cdot\mid m)$. $\mathrm{MVA}(\tau)=\sup\{\alpha\in[0,1]:\exists\beta$ uninformative$\}$. $R(\tau)=\dim\operatorname{span}(M)$. For a row-stochastic $N\times K$ matrix $\Pi$: $G(B)=\alpha I_K+(1-\alpha)B$; $\mathrm{MVA}(\Pi)=\sup\{\alpha\in[0,1]:\exists B$ stochastic, all rows of $\Pi G(B)$ equal$\}$; $\Lambda(\Pi)=\sup\{\alpha:\exists G\in\mathbb R^{K\times K},\ G\ge\alpha I_K,\ G1_K=1_K,\ D(\Pi)G=0\}$, with $D(\Pi)G=0$ written as equality of all rows of $\Pi G$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Section 3.5, Definition 3 and eq. (6), pp. 22–23 (PDF 23–24); Appendix A.4, eqs. (13)–(17), pp. 53–54 (PDF 54–55)

import Mathlib
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable

open MeasureTheory ProbabilityTheory

namespace RobustTrust

variable {Ω : Type} [Fintype Ω]

/-- `V₀ = sup_σ E_σ[u]`, the agent's optimal payoff in the absence of the adviser
(arXiv:2602.09490v3, Section 3.5, p. 22 (PDF 23)).

**Formalization Note.** Without an adviser a strategy is a private strategy and the agent's
belief is the prior `μ₀`, so `V₀ = sup_{σ̂} U(σ̂, μ₀) = U(μ₀)`. -/
noncomputable def noAdviceValue (D : DecisionProblem Ω) (μ₀ : Belief Ω) : ℝ :=
  indirectU D μ₀

/-- The value of an adviser `ΔV = V* − V₀` (arXiv:2602.09490v3, Section 3.5, p. 22 (PDF 23)). -/
noncomputable def valueOfAdvice (D : DecisionProblem Ω) (τ : Measure (Belief Ω)) (μ₀ : Belief Ω)
    (α : ℝ) : ℝ :=
  optValue D τ α - noAdviceValue D μ₀

/-- The misaligned strategy `β` makes the interim belief equal to the prior:
`P_β(· | m) = μ₀` for every message (arXiv:2602.09490v3, Definition 3, p. 22 (PDF 23)).

**Formalization Note.** Since `P_β(· | m)` is defined only almost surely with respect to the
message law, this says that the constant `μ₀` is a version of the posterior (`IsPosterior`),
i.e. `P_β(· | m) = μ₀` for almost every message (the "almost surely" reading of Appendix A.4,
p. 58 (PDF 59)). -/
def IsUninformative (τ : Measure (Belief Ω)) (α : ℝ) (β : ReportStrat Ω) (μ₀ : Belief Ω) : Prop :=
  IsPosterior τ α β (fun _ => μ₀)

/-- Minimal viable alignment (arXiv:2602.09490v3, Definition 3, p. 22 (PDF 23)): the smallest
upper bound (supremum) of the alignment probabilities `α ∈ [0, 1]` for which some strategy `β`
of the misaligned adviser makes the interim belief equal to the prior `μ₀`.

**Formalization Note.** A real supremum of a set containing `0` (at `α = 0`, the strategy that
draws the message from `τ` independently of the adviser's belief is uninformative) and contained
in `[0, 1]`, so it is the true supremum; it is not assumed to be attained. -/
noncomputable def mva (τ : Measure (Belief Ω)) (μ₀ : Belief Ω) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ β : ReportStrat Ω, IsUninformative τ α β μ₀}

/-- The rank `R(τ) = dim span(M)` of the adviser's information (arXiv:2602.09490v3,
equation (6), p. 23 (PDF 24)): the dimension of the linear span in `ℝ^Ω` of the support
`M = supp τ`. -/
noncomputable def adviceRank (τ : Measure (Belief Ω)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Subtype.val '' adviserSupport τ))

/-- A row-stochastic matrix (nonnegative entries, every row sums to one): the adviser's
information `Π` (`N × K`, `Π_{ij}` the probability of the `j`-th signal in the `i`-th state) and
the misaligned strategy `B` (`K × K`) of arXiv:2602.09490v3, Appendix A.4, p. 53 (PDF 54). -/
def IsRowStochastic {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  (∀ i j, 0 ≤ X i j) ∧ ∀ i, ∑ j, X i j = 1

/-- The overall garbling `G(B) = α I_K + (1 − α) B` (arXiv:2602.09490v3, equation (13), p. 54
(PDF 55)). -/
def garbling {k : ℕ} (α : ℝ) (B : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  α • (1 : Matrix (Fin k) (Fin k) ℝ) + (1 - α) • B

/-- All rows of a matrix are equal; for a row-stochastic `Π G` this is Blackwell
uninformativeness, equivalently `D(Π) G = 0` with `D(Π)` the row-difference matrix
(arXiv:2602.09490v3, equation (14), p. 54 (PDF 55)). -/
def RowsEqual {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i i', X i = X i'

/-- `MVA(Π)` (arXiv:2602.09490v3, Appendix A.4, p. 54 (PDF 55)): the maximal `α ∈ [0, 1]` for
which some stochastic `K × K` matrix `B` makes `Π G(B)` Blackwell uninformative; written as a
supremum (the paper shows it is attained). The set contains `0` and lies in `[0, 1]`. -/
noncomputable def mvaMat {n k : ℕ} (Pm : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  sSup {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ B : Matrix (Fin k) (Fin k) ℝ, IsRowStochastic B ∧ RowsEqual (Pm * garbling α B)}

/-- `Λ(Π) = max α` over `G ∈ ℝ^{K×K}`, `α ∈ ℝ` subject to `G ≥ α I_K` (entrywise), `G 1_K = 1_K`
and `D(Π) G = 0` (arXiv:2602.09490v3, equations (15)–(17), p. 54 (PDF 55)), written as a
supremum.

**Formalization Note.** Constraint (17) `D(Π) G = 0` is encoded as "all rows of `Π G` are
equal", which is the same condition. For `K ≥ 1` the feasible `α` are bounded by `1` (the
off-diagonal entries of `G` are nonnegative and its rows sum to one) and `α = 0` is feasible
with every row of `G` equal to `e₁`, so the supremum is the true maximum value. -/
noncomputable def lambdaLP {n k : ℕ} (Pm : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  sSup {α : ℝ | ∃ G : Matrix (Fin k) (Fin k) ℝ,
    (∀ i j, α * (1 : Matrix (Fin k) (Fin k) ℝ) i j ≤ G i j) ∧ (∀ i, ∑ j, G i j = 1) ∧
      RowsEqual (Pm * G)}

end RobustTrust



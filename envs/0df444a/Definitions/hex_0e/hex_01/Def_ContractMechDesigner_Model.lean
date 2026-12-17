-- Prove2me | Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
-- name    : ContractMechDesigner_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:29.088775+00:00
-- url     : https://prove2.me/theorems/0e01fed2-3b90-5b12-8b1f-da5eca544646
-- title:
--   §2.1, Definition 2.2 — instances, contracts, contracted contributions, mechanisms, DSIC, ex-post IR, utilities
-- statement:
--   An **instance** has $n$ agents (`Fin n`) and $m$ outcomes (`Fin m`), rewards $\lambda_j\ge0$, outcome distributions $\rho_i$ (probability vectors) and independent cost laws $G_i$ on $[0,\infty)$. It defines $\gamma_i=(\lambda_j\rho_{i,j})_j$, $r_i=\sum_j\gamma_{i,j}$, the transfer $\langle t,\gamma_i\rangle$ and the principal's share $\langle 1-t,\gamma_i\rangle$ under a contract $t\in\mathbb R^m_+$ (the linear contract $\alpha$ is $t=\alpha\mathbf 1$).
--
--   **Definition 2.2**: the contribution $w_i=r_i-c_i$ has law $F_i$; the contracted contribution $w_{t,i}=\langle t,\gamma_i\rangle-c_i$ has law $F_{t,i}$. An instance is admissible when every $F_i$ satisfies Assumption 2.3.
--
--   A **mechanism** is a pair of rules $x,p:\mathbb R^n\to\mathbb R^n$ on reported costs (allocation probabilities, payments to agents). It is feasible if $x_i\in[0,1]$ and $\sum_ix_i\le1$; DSIC if no agent gains by misreporting, whatever the others report; ex-post IR if $p_i(c)-c_ix_i(c)\ge0$; type spaces are the supports of the $G_i$. The intermediary's expected utility is $\mathbb E_c[\sum_i(\langle t,\gamma_i\rangle x_i(c)-p_i(c))]$ and the principal's $\mathbb E_c[\sum_i\langle1-t,\gamma_i\rangle x_i(c)]$. The same pair type describes single-item auctions on values (buyers pay $p_i$), with DSIC on value type spaces and expected revenue $\mathbb E_v[\sum_ip_i(v)]$.
--
--   **Formalization Note.** DSIC and IR quantify over true types and misreports in the supports (the revelation-principle type space; the page writes the domain as $\mathbb R^n_{\ge0}$). An admissible mechanism of the intermediary also has measurable rules and integrable payments, so its expected utility is a genuine expectation.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, §2.1, pp. 9–11 (PDF 10–12); Definition 2.2, p. 11 (PDF 12)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-!
# The three-party model (§2.1, Definition 2.2)

Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
§2.1, pp. 9–11 (PDF 10–12); Definition 2.2, p. 11 (PDF 12); Lemma C.3, p. 31 (PDF 32).

**Formalization Note.**
* Agents are `Fin n`, outcomes `Fin m`. An instance holds the rewards `λ_j ≥ 0`, the outcome
  distributions `ρ_i` (a probability vector per agent) and the cost laws `G_i` (probability laws on
  `[0, ∞)`); costs are independent, so the cost profile has law `Measure.pi G`.
* `gamma I i j = λ_j ρ_{i,j}` (reward profile `γ_i`), `reward I i = r_i = Σ_j γ_{i,j}`,
  `payment I t i = ⟨t, γ_i⟩`, `principalShare I t i = ⟨1 − t, γ_i⟩`.
* `contribLaw I i` is the law `F_i` of `w_i = r_i − c_i`; `contractedLaw I t i` is the law `F_{t,i}`
  of `w_{t,i} = ⟨t, γ_i⟩ − c_i` (Definition 2.2).
* A contract is `t : Fin m → ℝ` with `t ≥ 0` (limited liability, `t_j > 1` allowed); the linear
  contract `α` is `t = α·1`.
* A mechanism is a pair of maps `x, p : (Fin n → ℝ) → Fin n → ℝ` on reported cost profiles
  (allocation probabilities and payments to the agents). Agent `i`'s type space is the support of
  `G_i`; dominant-strategy incentive compatibility and ex-post individual rationality quantify over
  true type profiles in `Π_i supp G_i` and misreports in `supp G_i` (the type space of the revelation
  principle, footnote 8). The paper writes the domain as `ℝ^n_{≥0}`, which contains every type
  profile. An admissible mechanism is feasible, DSIC, ex-post IR and has measurable rules with
  integrable payments, so that the expected utilities below are the genuine expectations.
* The same pair type is used for single-item auctions on values (Lemma C.3), where `p` is the
  payment from the buyers to the seller.
-/

noncomputable section

/-- An instance of the three-party model (§2.1, pp. 9–10). -/
structure Instance (n m : ℕ) where
  /-- Reward `λ_j` of outcome `j`. -/
  lam : Fin m → ℝ
  lam_nonneg : ∀ j, 0 ≤ lam j
  /-- Outcome distribution `ρ_i` induced by agent `i`. -/
  rho : Fin n → Fin m → ℝ
  rho_nonneg : ∀ i j, 0 ≤ rho i j
  rho_sum : ∀ i, ∑ j, rho i j = 1
  /-- Cost law `G_i` of agent `i`. -/
  G : Fin n → Measure ℝ
  G_prob : ∀ i, IsProbabilityMeasure (G i)
  /-- Costs are non-negative. -/
  G_nonneg : ∀ i, G i (Iio 0) = 0

variable {n m : ℕ}

instance (I : Instance n m) (i : Fin n) : IsProbabilityMeasure (I.G i) := I.G_prob i

/-- The expected reward profile `γ_i = (λ_j ρ_{i,j})_j`. -/
def gamma (I : Instance n m) (i : Fin n) (j : Fin m) : ℝ := I.lam j * I.rho i j

/-- The expected reward `r_i = Σ_j λ_j ρ_{i,j}` of agent `i`. -/
def reward (I : Instance n m) (i : Fin n) : ℝ := ∑ j, gamma I i j

/-- The expected transfer `⟨t, γ_i⟩` to the intermediary when agent `i` does the task. -/
def payment (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) : ℝ := ∑ j, t j * gamma I i j

/-- The principal's expected utility `⟨1 − t, γ_i⟩` when agent `i` does the task. -/
def principalShare (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (1 - t j) * gamma I i j

/-- A contract: `t ∈ ℝ^m_+`. -/
def IsContract (t : Fin m → ℝ) : Prop := ∀ j, 0 ≤ t j

/-- The linear contract `α`, i.e. `t = α · 1`. -/
def linearContract (m : ℕ) (α : ℝ) : Fin m → ℝ := fun _ => α

/-- The law of the cost profile `c ∼ G = G_1 ⊗ ⋯ ⊗ G_n`. -/
def costLaw (I : Instance n m) : Measure (Fin n → ℝ) := Measure.pi I.G

/-- The contribution distribution `F_i`: the law of `w_i = r_i − c_i` (Definition 2.2). -/
def contribLaw (I : Instance n m) (i : Fin n) : Measure ℝ :=
  (I.G i).map fun c => reward I i - c

/-- The contracted contribution distribution `F_{t,i}`: the law of `w_{t,i} = ⟨t, γ_i⟩ − c_i`
(Definition 2.2). -/
def contractedLaw (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) : Measure ℝ :=
  (I.G i).map fun c => payment I t i - c

instance (I : Instance n m) (i : Fin n) : IsProbabilityMeasure (contribLaw I i) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    IsProbabilityMeasure (contractedLaw I t i) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

/-- Assumption 2.3 for every agent of the instance. -/
def Admissible (I : Instance n m) : Prop := ∀ i, Assumption23 (contribLaw I i)

/-- A mechanism (or a single-item auction): allocation probabilities `x` and payments `p`. -/
structure Mechanism (n : ℕ) where
  x : (Fin n → ℝ) → Fin n → ℝ
  p : (Fin n → ℝ) → Fin n → ℝ

/-- Feasibility: `x_i(c) ∈ [0, 1]` and `Σ_i x_i(c) ≤ 1` for every profile. -/
def IsFeasible (M : Mechanism n) : Prop :=
  ∀ c, (∀ i, 0 ≤ M.x c i ∧ M.x c i ≤ 1) ∧ ∑ i, M.x c i ≤ 1

/-- Utility of agent `i` with true cost `ci` at the reported profile `c`: `p_i(c) − c_i x_i(c)`. -/
def agentUtility (M : Mechanism n) (i : Fin n) (ci : ℝ) (c : Fin n → ℝ) : ℝ :=
  M.p c i - ci * M.x c i

/-- DSIC on the type spaces `T i` (costs): truthful reporting is a dominant strategy. -/
def IsDSIC (T : Fin n → Set ℝ) (M : Mechanism n) : Prop :=
  ∀ c : Fin n → ℝ, (∀ j, c j ∈ T j) → ∀ i, ∀ c' ∈ T i,
    agentUtility M i (c i) (Function.update c i c') ≤ agentUtility M i (c i) c

/-- Ex-post individual rationality on the type spaces `T i`. -/
def IsExPostIR (T : Fin n → Set ℝ) (M : Mechanism n) : Prop :=
  ∀ c : Fin n → ℝ, (∀ j, c j ∈ T j) → ∀ i, 0 ≤ agentUtility M i (c i) c

/-- The agents' type spaces: the supports of the cost laws. -/
def typeSpace (I : Instance n m) (i : Fin n) : Set ℝ := (I.G i).support

/-- An admissible mechanism of the intermediary: feasible, DSIC, ex-post IR, measurable, with
integrable payments. -/
def IsAdmissibleMechanism (I : Instance n m) (M : Mechanism n) : Prop :=
  IsFeasible M ∧ IsDSIC (typeSpace I) M ∧ IsExPostIR (typeSpace I) M ∧
    Measurable M.x ∧ Measurable M.p ∧ ∀ i, Integrable (fun c => M.p c i) (costLaw I)

/-- The intermediary's expected utility `E_c[Σ_i (⟨t, γ_i⟩ x_i(c) − p_i(c))]` (§2.1, p. 10). -/
def intermediaryUtility (I : Instance n m) (t : Fin m → ℝ) (M : Mechanism n) : ℝ :=
  ∫ c, ∑ i, (payment I t i * M.x c i - M.p c i) ∂(costLaw I)

/-- The principal's expected utility `E_c[Σ_i ⟨1 − t, γ_i⟩ x_i(c)]` under the mechanism `M`
(§2.1, p. 10). -/
def principalUtilityOf (I : Instance n m) (t : Fin m → ℝ) (M : Mechanism n) : ℝ :=
  ∫ c, ∑ i, principalShare I t i * M.x c i ∂(costLaw I)

/-- DSIC of a single-item auction on the value type spaces `V i`: buyer `i` with value `vi` at the
reported profile `v` gets `vi · x_i(v) − p_i(v)` (Lemma C.3, "truthful"). -/
def IsAuctionDSIC (V : Fin n → Set ℝ) (A : Mechanism n) : Prop :=
  ∀ v : Fin n → ℝ, (∀ j, v j ∈ V j) → ∀ i, ∀ v' ∈ V i,
    v i * A.x (Function.update v i v') i - A.p (Function.update v i v') i ≤ v i * A.x v i - A.p v i

/-- Expected revenue `E_v[Σ_i p_i(v)]` of a single-item auction with independent values
`v_i ∼ laws i`. -/
def auctionRevenue (laws : Fin n → Measure ℝ) [∀ i, SigmaFinite (laws i)] (A : Mechanism n) : ℝ :=
  ∫ v, ∑ i, A.p v i ∂(Measure.pi laws)

end

end ContractMechDesigner



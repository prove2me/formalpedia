-- Prove2me | Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
-- name    : StratAnalogMech_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:57:17.056605+00:00
-- url     : https://prove2.me/theorems/6bf5ea93-fc39-5eba-a4dd-93bfcc2e66e5
-- title:
--   Environments, mechanisms, expected utility, priors, Bayes–Nash equilibrium and dominant strategies
-- statement:
--   An **environment** $(I,Y,\mathcal T,U)$ has a finite set of agents $I$, an outcome space $Y$, type spaces $\mathcal T_i$ and Bernoulli utilities $u_i:\mathcal T_i\times Y\to\mathbb R$ (each $u_i(t_i,\cdot)$ measurable). A **mechanism** $X=(\mathcal A,\Phi)$ has action spaces $\mathcal A_i$ and a Markov kernel $\Phi:\mathcal A=\prod_i\mathcal A_i\to\Delta(Y)$.
--
--   For a mixed profile $A\in\Delta(\mathcal A)$ the **expected utility** is $U^X_j[t_j,A]=\mathbb E_{m\sim A}\big[\int_Y u_j(t_j,y)\,d\Phi(m)(y)\big]$; it is **finite** when the inner integral exists for $A$-a.e. $m$ and the outer integrand is $A$-integrable (footnote 2). $A_j\otimes A_{-j}$ is the product of agent $j$'s and the others' independent randomizations.
--
--   A **prior** is a law $F\in\Delta(\mathcal T)$ with, for each agent $i$, a Markov kernel $t_i\mapsto F(\cdot\mid t_i)\in\Delta(\mathcal T_{-i})$ disintegrating it. A **strategy profile** is a family of Markov kernels $\sigma_i:\mathcal T_i\to\Delta(\mathcal A_i)$; $A_{-i}(\sigma,F\mid t_i)$ is the law of the others' actions when $t_{-i}\sim F(\cdot\mid t_i)$ and each $j\neq i$ plays $\sigma_j(t_j)$.
--
--   **Definition 1.** $\sigma$ is a Bayes–Nash equilibrium of $X$ under $F$ if for every $i$ and every $t_i$, $\sigma_i(t_i)\otimes A_{-i}(\sigma,F\mid t_i)$ has finite expected utility and $U^X_i[t_i,A_i\otimes A_{-i}(\sigma,F\mid t_i)]\le U^X_i[t_i,\sigma_i(t_i)\otimes A_{-i}(\sigma,F\mid t_i)]$ for every $A_i\in\Delta(\mathcal A_i)$ with finite expected utility.
--
--   **Definition 9.** $s_i$ is dominant for $i$ if for every $t_i$ and every $\mu_{-i}\in\Delta(\mathcal A_{-i})$, $s_i(t_i)\otimes\mu_{-i}$ has finite expected utility and is at least as good as every $A_i\otimes\mu_{-i}$ with finite expected utility. $X$ admits dominant strategies for all agents if every agent has a dominant (Markov) strategy.
--
--   **Formalization Note** Mechanisms are bundled (`Mechanism E : Type 1`). Standard Borel spaces are not imposed in the general framework (only measurability of $u_i(t_i,\cdot)$ is used). The prior carries a fixed disintegration because Definition 1 uses the interim law at every type; the proof of Theorem 2 (p. 38) pushes this version forward.
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Section 3.1, footnotes 1–2, Definition 1 and Definition 9, pp. 5–7, 19

import Mathlib

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-!
# Environments, mechanisms, expected utility, priors, Bayes–Nash equilibrium, dominance

Feffer and Tokarski, *Strategically Analogous Mechanisms*, arXiv:2605.12802v2, Section 3.1
(pp. 5–7, Definition 1), footnotes 1–2 (p. 6) and Definition 9 (p. 19).

**Formalization Note.**
* An environment `(I, Y, T, U)` has a finite set of agents `I` (`[Fintype I]`; nonemptiness is a
  hypothesis where it matters), an outcome space `Y`, type spaces `T i` (measurable spaces) and
  Bernoulli utilities `u i : T i → Y → ℝ`, each `u i t` measurable in the outcome.
  The paper's footnote 2 (standard Borel spaces, jointly measurable utilities) is not imposed in
  the general framework: every result of Sections 3–5 that is stated for an arbitrary environment
  uses only measurability in the outcome; dropping it is a generalization that specializes to the
  paper's setting.
* A mechanism `X = (A, Φ)` is *bundled*: it carries its action types `A i` (with σ-algebras) and a
  Markov kernel `Φ : (∀ i, A i) → Δ(Y)`. Payoff analogies and comparisons range over all
  mechanisms of the environment, which needs a single type of mechanisms (`Mechanism E : Type 1`).
* `EU E X j t μ` is the paper's `U^X_j[t_j, μ] = E_{m∼μ}[∫_Y u_j(t_j,y) dΦ(m)(y)]`, the iterated
  integral as printed. `FiniteEU` is the paper's restriction (footnote 2) to payoff situations
  whose expected utility is finite: the inner integral exists for `μ`-a.e. profile and the outer
  integrand is integrable. Every definition below quantifies only over finite situations, so the
  Bochner integral's junk value `0` never enters a comparison.
* A prior is a law `F ∈ Δ(T)` *together with*, for every agent `i`, a Markov kernel
  `cond i : T_i → Δ(T_{-i})` disintegrating it (`Prior.IsValid`). Definition 1 uses the interim
  law `A_{-i}(σ,F|t_i)` at every type, which needs a fixed version of the conditional law; the
  proof of Theorem 2 (p. 38) pushes that version forward with `τ` ("by the definition of the
  pushforward prior τ#F").
* `Measure.map` along the merge map `A_i × A_{-i} → A` forms the product mixed profile
  `A_i ⊗ A_{-i}`; the merge map is measurable, so no junk value arises.
-/

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
  {T : I → Type} [∀ i, MeasurableSpace (T i)]

/-- An environment `(I, Y, T, U)` (p. 5): Bernoulli utilities `u_i : T_i × Y → ℝ`, measurable in
the outcome. Payoff types: agent `i`'s utility depends only on her own type (footnote 1). -/
structure Environment (I : Type) (Y : Type) [MeasurableSpace Y] (T : I → Type) where
  /-- the Bernoulli utility of agent `i` of type `t` from outcome `y` -/
  u : ∀ i, T i → Y → ℝ
  /-- utilities are measurable in the outcome -/
  measurable_u : ∀ i (t : T i), Measurable (u i t)

/-- A mechanism `X = (A, Φ)` for the environment `E` (p. 6): action spaces `A i` and an outcome
rule `Φ : A → Δ(Y)`, a Markov kernel (footnote 2). -/
structure Mechanism (E : Environment I Y T) where
  /-- agent `i`'s action space -/
  A : I → Type
  /-- the σ-algebra on agent `i`'s actions -/
  [instA : ∀ i, MeasurableSpace (A i)]
  /-- the outcome rule, a lottery over outcomes for every action profile -/
  Φ : Kernel (∀ i, A i) Y
  /-- the outcome rule is a Markov kernel -/
  [markov : IsMarkovKernel Φ]

attribute [instance] Mechanism.instA Mechanism.markov

variable {E : Environment I Y T}

/-- Action profiles `A = ∏_i A_i` of a mechanism. -/
abbrev Mechanism.Profile (X : Mechanism E) : Type := ∀ i, X.A i

/-- `Z_{-i} = ∏_{j ≠ i} Z_j`. -/
abbrev Others (Z : I → Type) (i : I) : Type := ∀ j : {j // j ≠ i}, Z j

/-- Restriction of a profile to the agents other than `i`. -/
def restrictOthers {Z : I → Type} (i : I) (z : ∀ j, Z j) : Others Z i := fun j => z j

/-- Reassemble a full profile from agent `i`'s coordinate and the others' coordinates. -/
def merge {Z : I → Type} (i : I) (a : Z i) (b : Others Z i) : ∀ j, Z j :=
  fun j => if h : j = i then h ▸ a else b ⟨j, h⟩

/-- `A_i ⊗ A_{-i} ∈ Δ(A)`: independent randomization by agent `i` according to `μ` and by the
others according to `ν` (Definition 1, p. 7). -/
noncomputable def prodProfile {Z : I → Type} [∀ i, MeasurableSpace (Z i)] (i : I)
    (μ : Measure (Z i)) (ν : Measure (Others Z i)) : Measure (∀ j, Z j) :=
  (μ.prod ν).map (fun p => merge i p.1 p.2)

/-- The pure profile `a` as the mixed profile `δ_a` (p. 7). -/
noncomputable abbrev pure (X : Mechanism E) (a : X.Profile) : Measure X.Profile :=
  Measure.dirac a

/-- Expected utility `U^X_j[t_j, μ] = E_{m∼μ}[∫_Y u_j(t_j, y) dΦ(m)(y)]` (p. 6). -/
noncomputable def EU (E : Environment I Y T) (X : Mechanism E) (j : I) (t : T j)
    (μ : Measure X.Profile) : ℝ :=
  ∫ m, (∫ y, E.u j t y ∂(X.Φ m)) ∂μ

/-- The expected utility `U^X_j[t_j, μ]` is finite (footnote 2): the inner integral exists for
`μ`-almost every profile and the outer integrand is `μ`-integrable. -/
def FiniteEU (E : Environment I Y T) (X : Mechanism E) (j : I) (t : T j)
    (μ : Measure X.Profile) : Prop :=
  (∀ᵐ m ∂μ, Integrable (E.u j t) (X.Φ m)) ∧ Integrable (fun m => ∫ y, E.u j t y ∂(X.Φ m)) μ

/-- A prior `F ∈ Δ(T)` with, for every agent `i`, a fixed version `cond i` of the conditional law
of `t_{-i}` given `t_i` (see the Formalization Note). -/
structure Prior (T : I → Type) [∀ i, MeasurableSpace (T i)] where
  /-- the joint law of the type profile -/
  law : Measure (∀ i, T i)
  /-- agent `i`'s interim belief about the others' types, as a function of her own type -/
  cond : ∀ i, Kernel (T i) (Others T i)

/-- `cond` is a disintegration of `law`: `law` is a probability measure, each `cond i` is Markov,
and the joint law of `(t_i, t_{-i})` is the marginal of `t_i` composed with `cond i`. -/
def Prior.IsValid (F : Prior T) : Prop :=
  IsProbabilityMeasure F.law ∧ (∀ i, IsMarkovKernel (F.cond i)) ∧
    ∀ i, F.law.map (fun t => (t i, restrictOthers i t)) =
      (F.law.map (fun t => t i)) ⊗ₘ (F.cond i)

/-- A strategy profile `σ = (σ_i)_i`, `σ_i : T_i → Δ(A_i)` a Markov kernel (p. 7, footnote 2). -/
structure Strategy (X : Mechanism E) where
  /-- agent `i`'s (mixed) strategy -/
  σ : ∀ i, Kernel (T i) (X.A i)
  /-- strategies are Markov kernels -/
  [markov : ∀ i, IsMarkovKernel (σ i)]

attribute [instance] Strategy.markov

/-- `A_{-i}(σ, F | t_i) ∈ Δ(A_{-i})`: the distribution of the other agents' actions induced by
`σ_{-i}` and agent `i`'s interim belief `F.cond i t_i` (p. 7, p. 10). -/
noncomputable def othersLaw (X : Mechanism E) (σ : Strategy X) (F : Prior T) (i : I) (t : T i) :
    Measure (Others X.A i) :=
  (F.cond i t).bind (fun s => Measure.pi (fun j : {j // j ≠ i} => σ.σ j (s j)))

/-- **Definition 1** (p. 7). `σ` is a Bayes–Nash equilibrium of `X` under the prior `F`: for every
agent `i` and *every* type `t_i`, `σ_i(t_i)` attains the maximum of
`U^X_i[t_i, A_i ⊗ A_{-i}(σ,F|t_i)]` over `A_i ∈ Δ(A_i)` (its own expected utility is finite and
at least that of every deviation with finite expected utility). -/
def IsBNE (X : Mechanism E) (F : Prior T) (σ : Strategy X) : Prop :=
  ∀ i (t : T i),
    FiniteEU E X i t (prodProfile i (σ.σ i t) (othersLaw X σ F i t)) ∧
      ∀ B : Measure (X.A i), IsProbabilityMeasure B →
        FiniteEU E X i t (prodProfile i B (othersLaw X σ F i t)) →
          EU E X i t (prodProfile i B (othersLaw X σ F i t)) ≤
            EU E X i t (prodProfile i (σ.σ i t) (othersLaw X σ F i t))

/-- **Definition 9** (p. 19). `s_i : T_i → Δ(A_i)` is dominant for agent `i` in `X`: for every
type `t_i` and every `μ_{-i} ∈ Δ(A_{-i})`, `s_i(t_i)` attains the maximum of
`U^X_i[t_i, A_i ⊗ μ_{-i}]` over `A_i ∈ Δ(A_i)`. -/
def IsDominant (X : Mechanism E) (i : I) (s : Kernel (T i) (X.A i)) : Prop :=
  ∀ (t : T i) (μ : Measure (Others X.A i)), IsProbabilityMeasure μ →
    FiniteEU E X i t (prodProfile i (s t) μ) ∧
      ∀ B : Measure (X.A i), IsProbabilityMeasure B →
        FiniteEU E X i t (prodProfile i B μ) →
          EU E X i t (prodProfile i B μ) ≤ EU E X i t (prodProfile i (s t) μ)

/-- `X` admits dominant strategies for all agents (p. 19). -/
def AdmitsDominant (X : Mechanism E) : Prop :=
  ∀ i, ∃ s : Kernel (T i) (X.A i), IsMarkovKernel s ∧ IsDominant X i s

end StratAnalogMech



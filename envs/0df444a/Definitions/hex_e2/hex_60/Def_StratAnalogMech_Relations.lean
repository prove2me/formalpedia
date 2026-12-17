-- Prove2me | Definitions.hex_e2.hex_60.Def_StratAnalogMech_Relations
-- name    : StratAnalogMech_Relations
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:18:58.686377+00:00
-- url     : https://prove2.me/theorems/e26049b3-aa7d-542e-8b40-e142fb282520
-- title:
--   Strategic equivalence, strategic analogy, relabelled priors and strategies, rules analogies
-- statement:
--   Action bijections $\alpha_i:\mathcal A_i\to\mathcal A'_i$ and type bijections $\tau_i:\mathcal T_i\to\mathcal T_i$ are measurable with measurable inverses; $\alpha(a)=(\alpha_i(a_i))_i$.
--
--   **Definition 7.** $X,X'$ are strategically equivalent through $\alpha$ if $U^X_i[t_i,a]=U^{X'}_i[t_i,\alpha(a)]$ for every $i$, $t_i$ and pure profile $a$ (both finite). A class is pairwise strategically equivalent.
--
--   **Definition 8.** $\mathcal L^{X,X'}_{\alpha,\tau}=\{(X,\tau_i(t_i),a)\Leftrightarrow_i(X',t_i,\alpha(a))\}$; $X,X'$ are strategically analogous through $(\alpha,\tau)$ if these pure situations have finite expected utility and $\mathcal L^{X,X'}_{\alpha,\tau}$ is valid; strategically analogous if some $(\alpha,\tau)$ works; a class is pairwise strategically analogous. With $\tau=\mathrm{id}$, $\mathcal L^{X,X'}_{\alpha,\mathrm{id}}$ is the analogy set of Theorem 1.
--
--   **Relabelling.** $\tau_\#F$ is the image of $F$ under $t\mapsto(\tau_i(t_i))_i$, with agent $i$'s interim belief at $s_i$ the image under $\tau_{-i}$ of $F(\cdot\mid\tau_i^{-1}(s_i))$. $\sigma'_i(t_i)=(\alpha_i)_\#\sigma_i(\tau_i(t_i))$.
--
--   **Definition 13.** $Y_X=\bigcup_a\operatorname{supp}\Phi(a)$. $X,X'$ are rules-analogous if there are action bijections $\alpha^r$ and a measurable bijection $\gamma^r:Y_X\to Y_{X'}$ with measurable inverse such that $\gamma^r_\#\Phi(a)=\Phi'(\alpha^r(a))$ for every pure $a$ (2). **Definition 14**, condition (4): $u_i(t_i,\gamma^r(y))=u_i(\tau^r_i(t_i),y)$ for all $y\in Y_X$; the induced payoff analogy is $\mathcal L^{X,X'}_{\alpha^r,\tau^r}$.
--
--   **Formalization Note** $\gamma^r$ is a measurable map $Y\to Y$ restricting to a bijection $Y_X\to Y_{X'}$ with a measurable inverse; values off $Y_X$ never matter since each $\Phi(a)$ is carried by its support.
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Definitions 7, 8, 13, 14 and Theorems 1–2, pp. 12, 14, 16, 18, 31–32

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model
import Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-!
# Strategic equivalence, strategic analogy, relabelled priors and strategies, rules analogies

Feffer and Tokarski, *Strategically Analogous Mechanisms*, arXiv:2605.12802v2: Definition 7
(strategic equivalence, p. 12), the analogy set of Theorem 1 (p. 14), Definition 8 (strategic
analogy and `L^{X,X'}_{α,τ}`, p. 16), `τ_#F` and `(α_i)_#σ_i(τ_i(t_i))` (pp. 14, 18, 38),
Definition 13 (rules analogy, pp. 31–32) and Definition 14 (induced payoff analogy, p. 32).

**Formalization Note.**
* All action, type and outcome bijections are measurable with measurable inverses (footnote 2):
  action and type bijections are `MeasurableEquiv`s; `τ_i : T_i ≃ᵐ T_i` (same environment).
* Every pure-profile payoff situation named in Definitions 7 and 8 is a payoff situation, hence
  has finite expected utility (footnote 2). `IsStratEquivalentVia` and `IsStratAnalogousVia`
  require this for every agent, type and pure profile; `analogySet X X' α τ` is the paper's
  `L^{X,X'}_{α,τ}`.
* `Prior.push τ F` is `τ_#F`: the joint law is the image of `F.law` under `t ↦ (τ_i(t_i))_i`, and
  agent `i`'s interim belief at `s_i` is the image under `τ_{-i}` of `F.cond i (τ_i⁻¹(s_i))`, the
  pushforward of the fixed disintegration used in the proof of Theorem 2 (p. 38).
* `relabelStrategy α τ σ` is `σ'_i(t_i) := (α_i)_#σ_i(τ_i(t_i))` (Theorems 1–2).
* Definition 13: `Y_X = ⋃_a supp Φ(a)` uses the topological support of a measure. The outcome
  bijection `γ^r : Y_X → Y_{X'}` is a measurable map `γ : Y → Y` restricting to a bijection
  `Y_X → Y_{X'}` with a measurable inverse on `Y_{X'}`; its values off `Y_X` never matter since
  every `Φ(a)` is carried by its support.
-/

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
  {T : I → Type} [∀ i, MeasurableSpace (T i)] {E : Environment I Y T}

/-- `α(a) = (α_i(a_i))_i` for a profile of action bijections. -/
def actionMap {X X' : Mechanism E} (α : ∀ i, X.A i ≃ᵐ X'.A i) (a : X.Profile) : X'.Profile :=
  fun i => α i (a i)

/-- `τ(t) = (τ_i(t_i))_i` for a profile of type bijections. -/
def typeMap (τ : ∀ i, T i ≃ᵐ T i) (t : ∀ i, T i) : ∀ i, T i := fun i => τ i (t i)

/-- **Definition 7** (p. 12). `X` and `X'` are strategically equivalent through `α`: for every
agent `i`, type `t_i` and pure profile `a`, `U^X_i[t_i, a] = U^{X'}_i[t_i, α(a)]` (both finite). -/
def IsStratEquivalentVia (X X' : Mechanism E) (α : ∀ i, X.A i ≃ᵐ X'.A i) : Prop :=
  ∀ i (t : T i) (a : X.Profile),
    FiniteEU E X i t (pure X a) ∧ FiniteEU E X' i t (pure X' (actionMap α a)) ∧
      EU E X i t (pure X a) = EU E X' i t (pure X' (actionMap α a))

/-- **Definition 7** (p. 12). `X` and `X'` are strategically equivalent. -/
def IsStratEquivalent (X X' : Mechanism E) : Prop :=
  ∃ α : ∀ i, X.A i ≃ᵐ X'.A i, IsStratEquivalentVia X X' α

/-- **Definition 7** (p. 12). A class of strategically equivalent mechanisms. -/
def IsStratEquivalentClass (C : Set (Mechanism E)) : Prop :=
  ∀ X ∈ C, ∀ X' ∈ C, IsStratEquivalent X X'

/-- **Definition 8** (p. 16). The analogy set
`L^{X,X'}_{α,τ} = {(X, τ_i(t_i), a) ⇔_i (X', t_i, α(a)) : i ∈ I, t_i ∈ T_i, a ∈ A}`.
With `τ = id` it is the analogy set of Theorem 1 (p. 14). -/
def analogySet (X X' : Mechanism E) (α : ∀ i, X.A i ≃ᵐ X'.A i) (τ : ∀ i, T i ≃ᵐ T i) :
    Set (Analogy E) :=
  {an | ∃ (i : I) (t : T i) (a : X.Profile) (p : IsProbabilityMeasure (pure X a))
      (p' : IsProbabilityMeasure (pure X' (actionMap α a)))
      (f : FiniteEU E X i (τ i t) (pure X a)) (f' : FiniteEU E X' i t (pure X' (actionMap α a))),
      an = ⟨i, X, τ i t, pure X a, X', t, pure X' (actionMap α a), p, p', f, f'⟩}

/-- **Definition 8** (p. 16). `X` and `X'` are strategically analogous through `(α, τ)`: every
pure situation `(X, τ_i(t_i), a)` and `(X', t_i, α(a))` is a payoff situation (finite expected
utility) and `L^{X,X'}_{α,τ}` is valid. -/
def IsStratAnalogousVia (X X' : Mechanism E) (α : ∀ i, X.A i ≃ᵐ X'.A i)
    (τ : ∀ i, T i ≃ᵐ T i) : Prop :=
  (∀ i (t : T i) (a : X.Profile),
      FiniteEU E X i (τ i t) (pure X a) ∧ FiniteEU E X' i t (pure X' (actionMap α a))) ∧
    IsValid (analogySet X X' α τ)

/-- **Definition 8** (p. 16). `X` and `X'` are strategically analogous. -/
def IsStratAnalogous (X X' : Mechanism E) : Prop :=
  ∃ (α : ∀ i, X.A i ≃ᵐ X'.A i) (τ : ∀ i, T i ≃ᵐ T i), IsStratAnalogousVia X X' α τ

/-- **Definition 8** (p. 16). A class of strategically analogous mechanisms: every pair of
mechanisms in the collection is strategically analogous. -/
def IsStratAnalogousClass (C : Set (Mechanism E)) : Prop :=
  ∀ X ∈ C, ∀ X' ∈ C, IsStratAnalogous X X'

/-- The pushforward prior `τ_#F` (p. 18) with the pushed interim kernels (p. 38). -/
noncomputable def Prior.push (τ : ∀ i, T i ≃ᵐ T i) (F : Prior T) : Prior T where
  law := F.law.map (typeMap τ)
  cond i := Kernel.mapOfMeasurable ((F.cond i).comap (τ i).symm (τ i).symm.measurable)
    (fun s (j : {j // j ≠ i}) => τ j.1 (s j))
    (measurable_pi_lambda _ fun j => (τ j.1).measurable.comp (measurable_pi_apply j))

/-- The relabelled strategy profile `σ'_i(t_i) := (α_i)_#σ_i(τ_i(t_i))` (Theorems 1–2). -/
noncomputable def relabelStrategy {X X' : Mechanism E} (α : ∀ i, X.A i ≃ᵐ X'.A i)
    (τ : ∀ i, T i ≃ᵐ T i) (σ : Strategy X) : Strategy X' where
  σ i := Kernel.mapOfMeasurable ((σ.σ i).comap (τ i) (τ i).measurable) (α i) (α i).measurable
  markov i := by
    rw [Kernel.mapOfMeasurable_eq_map]
    exact Kernel.IsMarkovKernel.map _ (α i).measurable

section Rules

variable [TopologicalSpace Y]

/-- `Y_X = ⋃_{a ∈ A} supp Φ(a)`, the attainable outcomes of `X` (p. 31). -/
def attainable (X : Mechanism E) : Set Y := ⋃ a : X.Profile, (X.Φ a).support

/-- **Definition 13** (pp. 31–32), via given maps: `α^r` and `γ^r` form a rules analogy from `X` to
`X'`: `γ` is a measurable bijection `Y_X → Y_{X'}` with a measurable inverse and
`γ_#(Φ(a)) = Φ'(α(a))` for every pure profile `a` (equation (2)). -/
def IsRulesAnalogyVia (X X' : Mechanism E) (α : ∀ i, X.A i ≃ᵐ X'.A i) (γ : Y → Y) : Prop :=
  Measurable γ ∧ Set.BijOn γ (attainable X) (attainable X') ∧
    (∃ γ' : Y → Y, Measurable γ' ∧ Set.InvOn γ' γ (attainable X) (attainable X')) ∧
    ∀ a : X.Profile, (X.Φ a).map γ = X'.Φ (actionMap α a)

/-- **Definition 13** (p. 31). `X` and `X'` are rules-analogous. -/
def IsRulesAnalogous (X X' : Mechanism E) : Prop :=
  ∃ (α : ∀ i, X.A i ≃ᵐ X'.A i) (γ : Y → Y), IsRulesAnalogyVia X X' α γ

/-- **Definition 13** (p. 32). A class of rules-analogous mechanisms. -/
def IsRulesAnalogousClass (C : Set (Mechanism E)) : Prop :=
  ∀ X ∈ C, ∀ X' ∈ C, IsRulesAnalogous X X'

/-- **Definition 14** (p. 32), condition (4): the type bijections `τ^r` offset the outcome map
`γ^r` on attainable outcomes, `u_i(t_i, γ^r(y)) = u_i(τ^r_i(t_i), y)` for all `y ∈ Y_X`; the
induced payoff analogy is then `L^{X,X'}_{α^r,τ^r}` (`analogySet`). -/
def OffsetsOutcomeMap (X : Mechanism E) (γ : Y → Y) (τ : ∀ i, T i ≃ᵐ T i) : Prop :=
  ∀ i (t : T i), ∀ y ∈ attainable X, E.u i t (γ y) = E.u i (τ i t) y

end Rules

end StratAnalogMech



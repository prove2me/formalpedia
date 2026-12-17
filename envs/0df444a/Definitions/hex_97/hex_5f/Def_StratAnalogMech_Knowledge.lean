-- Prove2me | Definitions.hex_97.hex_5f.Def_StratAnalogMech_Knowledge
-- name    : StratAnalogMech_Knowledge
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:11:05.288704+00:00
-- url     : https://prove2.me/theorems/975ff4fd-74cf-5c2a-8e93-9d7cecfc3dc3
-- title:
--   Payoff comparisons, awareness, common knowledge, payoff analogies, closure and validity
-- statement:
--   A **payoff situation** for agent $j$ is $(X,t_j,A)$ with $A\in\Delta(\mathcal A)$ of finite expected utility. A **payoff comparison** $U^X_j[t_j,A_1]\ge U^X_j[t_j,A_2]$ is an ordered pair of situations with the same mechanism, agent and type; $\mathfrak R$ is the set of all comparisons and $\mathfrak R^{\rm true}$ the true ones.
--
--   An **awareness profile** is $\omega=(\mathcal R^\omega_i)_i\in\Omega=\prod_i 2^{\mathfrak R}$; each agent has a family $\mathfrak E_i\subseteq 2^\Omega\setminus\{\emptyset\}$ (nonempty) of possible entertainment sets. **Definition 2:** an event $E\subseteq\Omega$ is common knowledge if $\mathcal E\subseteq E$ for every $i$ and $\mathcal E\in\mathfrak E_i$. **Definition 3:** it is common knowledge that the equilibrium $\sigma$ of $X$ at $F$ is an equilibrium if for all $i,h,j$, $\mathcal E\in\mathfrak E_i$, $\omega\in\mathcal E$, $t_j$ and $A_j\in\Delta(\mathcal A_j)$, the comparison $U^X_j[t_j,\sigma_j(t_j)\otimes A_{-j}(\sigma,F\mid t_j)]\ge U^X_j[t_j,A_j\otimes A_{-j}(\sigma,F\mid t_j)]$ belongs to $\mathcal R^\omega_h$.
--
--   A **payoff analogy** $(X,t_j,A)\Leftrightarrow_j(X',t'_j,A')$ is an ordered pair of situations of the same agent in any two mechanisms; $\mathfrak L$ is the set of all of them. **Definition 4:** for $\mathcal L\subseteq\mathfrak L$, $\bar{\mathcal L}$ is the smallest superset closed under (i) symmetry (reversal) and (ii) mixtures: if $(X,t_j,A^s)\Leftrightarrow_j(X',t'_j,A'^s)\in\bar{\mathcal L}$ for every $s$ of a probability space $(S,\mu)$, with $s\mapsto A^s,A'^s$ measurable, then $(X,t_j,\int_S A^s d\mu)\Leftrightarrow_j(X',t'_j,\int_S A'^s d\mu)\in\bar{\mathcal L}$. A comparison set $\mathcal R$ is **closed under** $\mathcal L$ if whenever $(X,t_j,A^1)\Leftrightarrow_j(X',t'_j,A^3)$ and $(X,t_j,A^2)\Leftrightarrow_j(X',t'_j,A^4)$ are in $\bar{\mathcal L}$, $(U^X_j[t_j,A^1]\ge U^X_j[t_j,A^2])\in\mathcal R$ implies $(U^{X'}_j[t'_j,A^3]\ge U^{X'}_j[t'_j,A^4])\in\mathcal R$.
--
--   **Definition 5:** $\mathcal L$ is **valid** if for every $\mathcal R\subseteq\mathfrak R^{\rm true}$ the smallest set containing $\mathcal R$ and closed under $\mathcal L$ is contained in $\mathfrak R^{\rm true}$. **Definition 6:** it is common knowledge that agents reason according to $\mathcal L$ if $\mathcal E\subseteq\bigcap_j\{\omega:\mathcal R^\omega_j\text{ is closed under }\mathcal L\}$ for every $i$ and $\mathcal E\in\mathfrak E_i$.
--
--   **Formalization Note** Finiteness proofs are fields of comparisons and analogies (footnote 2). $\bar{\mathcal L}$ is an inductive predicate; mixtures range over $S$ in `Type` (no loss: a mixture depends only on the image of $\mu$). The generated comparison set is the intersection of all closed supersets.
-- source:
--   Feffer and Tokarski, Strategically Analogous Mechanisms, arXiv:2605.12802v2, Sections 3.2–3.3, Definitions 2–6, pp. 7–12

import Mathlib
import Definitions.hex_6b.hex_f5.Def_StratAnalogMech_Model

open MeasureTheory ProbabilityTheory

namespace StratAnalogMech

/-!
# Payoff comparisons, awareness, common knowledge, payoff analogies and validity

Feffer and Tokarski, *Strategically Analogous Mechanisms*, arXiv:2605.12802v2, Sections 3.2–3.3
(pp. 7–12): payoff situations and comparisons, `ℜ` and `ℜ_true` (pp. 7–8), awareness profiles
and entertainment families (p. 8), Definition 2 (common knowledge, p. 9), Definition 3 (common
knowledge of an equilibrium, pp. 9–10), payoff analogies `𝔏` and Definition 4 (closure `𝓛̄` and
closed comparison sets, p. 10), Definition 5 (validity, p. 11), Definition 6 (common knowledge of
reasoning, p. 12).

**Formalization Note.**
* A payoff situation `(X, t_j, A)` is restricted to probability measures `A` with finite expected
  utility (footnote 2); the proofs of these facts are fields of `Comparison` and `Analogy`, so `ℜ`
  (`Comparison E`) and `𝔏` (`Analogy E`) contain exactly the comparisons and analogies between
  such situations. Comparisons are syntactic objects; `Comparison.IsTrue` is membership in
  `ℜ_true`.
* `Closure L` is the smallest set of analogies containing `L` and closed under (i) reversal and
  (ii) mixtures, an inductive predicate. A mixture is taken over a probability space `(S, μ)` with
  `S : Type` and measurable families `s ↦ A^s`, `s ↦ A'^s` (Giry σ-algebra); `∫_S A^s dμ` is
  `μ.bind A`. Quantifying over `S : Type` loses nothing: a mixture only depends on the image of
  `μ` on `Δ(A) × Δ(A')`. As everywhere, the mixed situations must have finite expected utility.
  Symmetry (i) is an "if and only if"; since reversal is an involution, closure under reversal is
  the same condition.
* The comparison set generated by `R` and closed under `L` (Definition 5) is the intersection of
  all closed supersets of `R`.
* An awareness profile `ω ∈ Ω = ∏_i 2^ℜ` is a function `I → Set (Comparison E)`; the families
  `𝔈_i ⊆ 2^Ω ∖ {∅}` are a function `I → Set (Set (Awareness E))` (`IsEntertainmentFamilies`:
  nonempty and without the empty set).
-/

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Type} [MeasurableSpace Y]
  {T : I → Type} [∀ i, MeasurableSpace (T i)]

/-- A payoff comparison `U^X_j[t_j, A₁] ≥ U^X_j[t_j, A₂]` (p. 7): an ordered pair of payoff
situations with the same mechanism, agent and type. -/
structure Comparison (E : Environment I Y T) where
  /-- the agent -/
  j : I
  /-- the mechanism -/
  X : Mechanism E
  /-- the agent's type -/
  t : T j
  /-- the mixed profile on the left -/
  A₁ : Measure X.Profile
  /-- the mixed profile on the right -/
  A₂ : Measure X.Profile
  prob₁ : IsProbabilityMeasure A₁
  prob₂ : IsProbabilityMeasure A₂
  fin₁ : FiniteEU E X j t A₁
  fin₂ : FiniteEU E X j t A₂

variable {E : Environment I Y T}

/-- The comparison's inequality holds: membership in `ℜ_true` (p. 8). -/
def Comparison.IsTrue (c : Comparison E) : Prop :=
  EU E c.X c.j c.t c.A₂ ≤ EU E c.X c.j c.t c.A₁

/-- `ℜ_true`, the comparisons whose inequality is true (p. 8). -/
def trueComparisons (E : Environment I Y T) : Set (Comparison E) := {c | c.IsTrue}

/-- An awareness profile `ω = (𝓡^ω_i)_i ∈ Ω = ∏_i 2^ℜ` (p. 8). -/
abbrev Awareness (E : Environment I Y T) : Type 1 := I → Set (Comparison E)

/-- The families `𝔈_i ⊆ 2^Ω ∖ {∅}` of possible entertainment sets are nonempty and do not contain
the empty set (p. 8). -/
def IsEntertainmentFamilies (𝔈 : I → Set (Set (Awareness E))) : Prop :=
  ∀ i, (𝔈 i).Nonempty ∧ ∅ ∉ 𝔈 i

/-- **Definition 2** (p. 9). The event `Ev ⊆ Ω` is common knowledge: `ℰ ⊆ Ev` for every agent `i`
and every `ℰ ∈ 𝔈_i`. -/
def IsCommonKnowledge (𝔈 : I → Set (Set (Awareness E))) (Ev : Set (Awareness E)) : Prop :=
  ∀ i, ∀ ℰ ∈ 𝔈 i, ℰ ⊆ Ev

/-- **Definition 2** (p. 9), second part: the comparison `r` is common knowledge. -/
def IsCommonKnowledgeComparison (𝔈 : I → Set (Set (Awareness E))) (r : Comparison E) : Prop :=
  IsCommonKnowledge 𝔈 {ω | ∀ j, r ∈ ω j}

/-- **Definition 3** (pp. 9–10). `σ` is an equilibrium of `X` under `F` and it is common knowledge
that it is: for all `i, h, j`, `ℰ ∈ 𝔈_i`, `ω ∈ ℰ`, `t_j` and `A_j ∈ Δ(A_j)`, the comparison
`U^X_j[t_j, σ_j(t_j) ⊗ A_{-j}(σ,F|t_j)] ≥ U^X_j[t_j, A_j ⊗ A_{-j}(σ,F|t_j)]` belongs to `𝓡^ω_h`
(whenever the deviation's expected utility is finite, so that the comparison is in `ℜ`). -/
def IsCKEquilibrium (𝔈 : I → Set (Set (Awareness E))) (X : Mechanism E) (F : Prior T)
    (σ : Strategy X) : Prop :=
  IsBNE X F σ ∧
    ∀ i h j, ∀ ℰ ∈ 𝔈 i, ∀ ω ∈ ℰ, ∀ (t : T j) (B : Measure (X.A j)), IsProbabilityMeasure B →
      ∀ (p₁ : IsProbabilityMeasure (prodProfile j (σ.σ j t) (othersLaw X σ F j t)))
        (p₂ : IsProbabilityMeasure (prodProfile j B (othersLaw X σ F j t)))
        (f₁ : FiniteEU E X j t (prodProfile j (σ.σ j t) (othersLaw X σ F j t)))
        (f₂ : FiniteEU E X j t (prodProfile j B (othersLaw X σ F j t))),
        (⟨j, X, t, prodProfile j (σ.σ j t) (othersLaw X σ F j t),
          prodProfile j B (othersLaw X σ F j t), p₁, p₂, f₁, f₂⟩ : Comparison E) ∈ ω h

/-- A payoff analogy `(X, t_j, A) ⇔_j (X', t'_j, A')` (p. 10) between two payoff situations of the
same agent, in any two mechanisms. -/
structure Analogy (E : Environment I Y T) where
  /-- the agent -/
  j : I
  /-- the first mechanism -/
  X : Mechanism E
  /-- the type in the first situation -/
  t : T j
  /-- the mixed profile in the first situation -/
  A : Measure X.Profile
  /-- the second mechanism -/
  X' : Mechanism E
  /-- the type in the second situation -/
  t' : T j
  /-- the mixed profile in the second situation -/
  A' : Measure X'.Profile
  prob : IsProbabilityMeasure A
  prob' : IsProbabilityMeasure A'
  fin : FiniteEU E X j t A
  fin' : FiniteEU E X' j t' A'

/-- The reversed analogy `(X', t'_j, A') ⇔_j (X, t_j, A)`. -/
def Analogy.symm (a : Analogy E) : Analogy E :=
  ⟨a.j, a.X', a.t', a.A', a.X, a.t, a.A, a.prob', a.prob, a.fin', a.fin⟩

/-- **Definition 4** (p. 10), the closure `𝓛̄ ⊇ 𝓛`: the smallest set of analogies containing `L`
that is closed under (i) symmetry and (ii) mixtures over probability spaces. -/
inductive Closure (L : Set (Analogy E)) : Analogy E → Prop
  | base {a : Analogy E} : a ∈ L → Closure L a
  | symm {a : Analogy E} : Closure L a → Closure L a.symm
  | mix {j : I} {X X' : Mechanism E} {t t' : T j} (S : Type) [MeasurableSpace S]
      (μ : Measure S) [IsProbabilityMeasure μ]
      (A : S → Measure X.Profile) (A' : S → Measure X'.Profile)
      (hA : Measurable A) (hA' : Measurable A')
      (prob : ∀ s, IsProbabilityMeasure (A s)) (prob' : ∀ s, IsProbabilityMeasure (A' s))
      (fin : ∀ s, FiniteEU E X j t (A s)) (fin' : ∀ s, FiniteEU E X' j t' (A' s))
      (h : ∀ s, Closure L ⟨j, X, t, A s, X', t', A' s, prob s, prob' s, fin s, fin' s⟩)
      (pm : IsProbabilityMeasure (μ.bind A)) (pm' : IsProbabilityMeasure (μ.bind A'))
      (fm : FiniteEU E X j t (μ.bind A)) (fm' : FiniteEU E X' j t' (μ.bind A')) :
      Closure L ⟨j, X, t, μ.bind A, X', t', μ.bind A', pm, pm', fm, fm'⟩

/-- **Definition 4** (p. 10). The comparison set `R ⊆ ℜ` is closed under `L`: whenever
`(X,t_j,A¹) ⇔_j (X',t'_j,A³)` and `(X,t_j,A²) ⇔_j (X',t'_j,A⁴)` are in `𝓛̄`,
`(U^X_j[t_j,A¹] ≥ U^X_j[t_j,A²]) ∈ R` implies `(U^{X'}_j[t'_j,A³] ≥ U^{X'}_j[t'_j,A⁴]) ∈ R`. -/
def ClosedUnder (L : Set (Analogy E)) (R : Set (Comparison E)) : Prop :=
  ∀ (j : I) (X X' : Mechanism E) (t t' : T j) (A₁ A₂ : Measure X.Profile)
    (A₃ A₄ : Measure X'.Profile)
    (p₁ : IsProbabilityMeasure A₁) (p₂ : IsProbabilityMeasure A₂)
    (p₃ : IsProbabilityMeasure A₃) (p₄ : IsProbabilityMeasure A₄)
    (f₁ : FiniteEU E X j t A₁) (f₂ : FiniteEU E X j t A₂)
    (f₃ : FiniteEU E X' j t' A₃) (f₄ : FiniteEU E X' j t' A₄),
    Closure L ⟨j, X, t, A₁, X', t', A₃, p₁, p₃, f₁, f₃⟩ →
    Closure L ⟨j, X, t, A₂, X', t', A₄, p₂, p₄, f₂, f₄⟩ →
    (⟨j, X, t, A₁, A₂, p₁, p₂, f₁, f₂⟩ : Comparison E) ∈ R →
    (⟨j, X', t', A₃, A₄, p₃, p₄, f₃, f₄⟩ : Comparison E) ∈ R

/-- The smallest comparison set containing `R` and closed under `L` (Definition 5): the
intersection of all closed supersets of `R`. -/
def compClosure (L : Set (Analogy E)) (R : Set (Comparison E)) : Set (Comparison E) :=
  ⋂₀ {R' | R ⊆ R' ∧ ClosedUnder L R'}

/-- **Definition 5** (p. 11). The analogy set `L ⊆ 𝔏` is valid: for every `R ⊆ ℜ_true`, the
smallest set containing `R` and closed under `L` is contained in `ℜ_true`. -/
def IsValid (L : Set (Analogy E)) : Prop :=
  ∀ R ⊆ trueComparisons E, compClosure L R ⊆ trueComparisons E

/-- **Definition 6** (p. 12), first part: agent `i` with entertainment set `ℰ_i` believes that
agent `j` reasons according to `L`. -/
def BelievesReasons (L : Set (Analogy E)) (ℰ : Set (Awareness E)) (j : I) : Prop :=
  ∀ ω ∈ ℰ, ClosedUnder L (ω j)

/-- **Definition 6** (p. 12). It is common knowledge that agents reason according to `L`:
`ℰ ⊆ ⋂_j {ω : 𝓡^ω_j is closed under L}` for every `i` and `ℰ ∈ 𝔈_i`. -/
def IsCKReasoning (𝔈 : I → Set (Set (Awareness E))) (L : Set (Analogy E)) : Prop :=
  IsCommonKnowledge 𝔈 {ω | ∀ j, ClosedUnder L (ω j)}

end StratAnalogMech



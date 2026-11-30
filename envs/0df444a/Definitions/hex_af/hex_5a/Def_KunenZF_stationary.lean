-- Prove2me | Definitions.hex_af.hex_5a.Def_KunenZF_stationary
-- name    : KunenZF_stationary
-- status  : Definition
-- author  : @teargosling
-- created : 2026-11-27T08:39:38.647319+00:00
-- url     : https://prove2.me/theorems/af5aaad3-6ae2-4083-846e-719668343d0f
-- title:
--   Ordinals, Hartogs successors, clubs, and stationary partitions in $\{\in\}$-structures
-- statement:
--   Defines core set-theoretic predicates semantically on any pure $\{\in\}$-structure $M$ (`ContinuumHypothesis.setLang.Structure M`), providing a reusable interface for combinatorial set theory inside first-order models of $\mathrm{ZF}$ and $\mathrm{ZFC}$.
--
--   Writing $a \in^M b$ for `MemZ a b`, the module defines:
--
--   1. Basic set notions: inclusion `SubZ`, empty set `IsEmpZ`, von Neumann successor `IsSuccZ`, inductive sets `IsIndZ`, the least inductive set $\omega$ (`IsOmegaZ`), singletons `IsSingZ`, unordered pairs `IsDblZ`, Kuratowski ordered pairs `IsPairZ` and pair membership `PairInZ`, and big union `IsUnionZ`.
--   2. Ordinals, functions, and cardinals: transitivity `IsTransZ`, von Neumann ordinals `IsOrdZ`, functions `IsFunZ`, injections `IsInjZ` and injectability `InjectsZ`, initial ordinals (cardinals) `IsCardZ`, Hartogs successors $\mu = \lambda^+$ (`IsHartogsZ`), and cofinality bounds $\operatorname{cf}(\mu) > \lambda$ (`HasCfGtZ`).
--   3. Club and stationary combinatorics: closed unbounded subsets `IsClubZ`, stationary subsets `IsStationaryZ`, ordinals of countable cofinality `IsCofOmegaZ`, and $\kappa$-indexed partitions of $\operatorname{Cof}_\omega(\mu)$ into pairwise disjoint stationary subsets (`IsStatPartitionZ`).
--
--   **Formalization Note:** Every predicate is defined purely in terms of the binary membership relation `ContinuumHypothesis.SetRel.mem` without extra ambient axioms, so downstream theorems can import `Definitions.Def_KunenZF_stationary` over either pure `ContinuumHypothesis.setLang` or expanded `KunenZF.setLangJ` models.
-- source:
--   Thomas Jech, Set Theory, 3rd Millennium Edition (2003), Chapters 2, 3, 5, and 8 (Lemma 8.8, Theorem 8.10); Stanislaw Ulam, Fundamenta Mathematicae 16 (1930), 140-150; Joel David Hamkins, Greg Kirmayer, and Norman Lewis Perlmutter, Annals of Pure and Applied Logic 163 (2012), 1872-1890, Theorem 5, https://arxiv.org/abs/1106.1951.

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_4d.hex_bb.Def_CH_ZFC

/-!
# Ordinals, Hartogs successors, clubs, and stationary partitions in `{∈}`-structures

Defines standard set-theoretic predicates semantically on any `ContinuumHypothesis.setLang`-structure
`M`: membership, inclusion, ordinals, `ω`, Kuratowski ordered pairs, functions, injections,
cardinals, Hartogs successors `λ⁺`, cofinality bounds `cf(μ) > λ`, closed unbounded (club) sets,
stationary sets, countable cofinality `Cof_ω`, and `κ`-indexed stationary partitions of `Cof_ω(μ)`.
-/

universe u

namespace KunenZF

open FirstOrder FirstOrder.Language

section StationaryZFC

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- Membership relation in a `{∈}`-structure `M`. -/
def MemZ (a b : M) : Prop :=
  Structure.RelMap (L := ContinuumHypothesis.setLang) ContinuumHypothesis.SetRel.mem ![a, b]

/-- Inclusion `a ⊆ b` in `M`. -/
def SubZ (a b : M) : Prop :=
  ∀ z : M, MemZ z a → MemZ z b

/-- `e` is the empty set `∅` in `M`. -/
def IsEmpZ (e : M) : Prop :=
  ∀ z : M, ¬ MemZ z e

/-- `s` is the von Neumann successor `a ∪ {a}` in `M`. -/
def IsSuccZ (s a : M) : Prop :=
  ∀ z : M, MemZ z s ↔ MemZ z a ∨ z = a

/-- `w` is an inductive set in `M`. -/
def IsIndZ (w : M) : Prop :=
  (∃ e : M, IsEmpZ e ∧ MemZ e w) ∧ ∀ a : M, MemZ a w → ∃ s : M, IsSuccZ s a ∧ MemZ s w

/-- `w` is `ω`, the least inductive set in `M`. -/
def IsOmegaZ (w : M) : Prop :=
  IsIndZ w ∧ ∀ u : M, IsIndZ u → SubZ w u

/-- `s` is the singleton `{a}` in `M`. -/
def IsSingZ (s a : M) : Prop :=
  ∀ z : M, MemZ z s ↔ z = a

/-- `d` is the unordered pair `{a, b}` in `M`. -/
def IsDblZ (d a b : M) : Prop :=
  ∀ z : M, MemZ z d ↔ z = a ∨ z = b

/-- `p` is the Kuratowski ordered pair `⟨a, b⟩ = {{a}, {a, b}}` in `M`. -/
def IsPairZ (p a b : M) : Prop :=
  ∀ w : M, MemZ w p ↔ IsSingZ w a ∨ IsDblZ w a b

/-- `⟨a, b⟩ ∈ f` in `M`. -/
def PairInZ (f a b : M) : Prop :=
  ∃ p : M, IsPairZ p a b ∧ MemZ p f

/-- `u` is the big union `⋃ x` in `M`. -/
def IsUnionZ (u x : M) : Prop :=
  ∀ z : M, MemZ z u ↔ ∃ y : M, MemZ y x ∧ MemZ z y

/-- `t` is a transitive set in `M`. -/
def IsTransZ (t : M) : Prop :=
  ∀ x : M, MemZ x t → SubZ x t

/-- `α` is a von Neumann ordinal in `M`. -/
def IsOrdZ (α : M) : Prop :=
  IsTransZ α ∧ ∀ β : M, MemZ β α → IsTransZ β

/-- `f` (restricted to `A`) is a function from `A` into `B` in `M`. -/
def IsFunZ (f A B : M) : Prop :=
  (∀ a : M, MemZ a A → ∃ b : M, MemZ b B ∧ PairInZ f a b) ∧
  (∀ a b₁ b₂ : M, MemZ a A → PairInZ f a b₁ → PairInZ f a b₂ → b₁ = b₂)

/-- `f` (restricted to `A`) is an injection from `A` into `B` in `M`. -/
def IsInjZ (f A B : M) : Prop :=
  IsFunZ f A B ∧
  (∀ a₁ a₂ b : M, MemZ a₁ A → MemZ a₂ A → PairInZ f a₁ b → PairInZ f a₂ b → a₁ = a₂)

/-- There exists an injection from `A` into `B` in `M`. -/
def InjectsZ (A B : M) : Prop :=
  ∃ f : M, IsInjZ f A B

/-- `κ` is a cardinal (initial ordinal) in `M`: no smaller ordinal receives an injection from `κ`. -/
def IsCardZ (κ : M) : Prop :=
  IsOrdZ κ ∧ ∀ α : M, MemZ α κ → ¬ InjectsZ κ α

/-- `μ` is the Hartogs successor `λ⁺` of `λ` in `M`: the least ordinal that does not inject into `λ`. -/
def IsHartogsZ (μ lam : M) : Prop :=
  IsOrdZ μ ∧ ¬ InjectsZ μ lam ∧ ∀ β : M, MemZ β μ → InjectsZ β lam

/-- Every function `g : lam → μ` in `M` is bounded below `μ` (`cf(μ) > lam`). -/
def HasCfGtZ (μ lam : M) : Prop :=
  ∀ g : M, IsFunZ g lam μ → ∃ δ : M, MemZ δ μ ∧ ∀ α y : M, MemZ α lam → PairInZ g α y → MemZ y δ

/-- `E` is a closed unbounded (club) subset of `μ` in `M`. -/
def IsClubZ (E μ : M) : Prop :=
  SubZ E μ ∧
  (∀ γ : M, MemZ γ μ → ∃ δ : M, MemZ δ E ∧ MemZ γ δ) ∧
  (∀ x u : M, SubZ x E → (∃ y : M, MemZ y x) → IsUnionZ u x → MemZ u μ → MemZ u E)

/-- `A` is a stationary subset of `μ` in `M`: it meets every club in `μ`. -/
def IsStationaryZ (A μ : M) : Prop :=
  SubZ A μ ∧ ∀ E : M, IsClubZ E μ → ∃ β : M, MemZ β A ∧ MemZ β E

/-- `β` has countable cofinality in `M`: `β` is nonempty and admits a cofinal map `f : ω → β`. -/
def IsCofOmegaZ (β : M) : Prop :=
  (∃ z : M, MemZ z β) ∧
  ∃ w f : M, IsOmegaZ w ∧ IsFunZ f w β ∧
    ∀ ξ : M, MemZ ξ β → ∃ n y : M, MemZ n w ∧ PairInZ f n y ∧ MemZ ξ y

/-- `S` is a `κ`-indexed partition of `Cof_ω(μ)` into pairwise disjoint stationary subsets of `μ`. -/
def IsStatPartitionZ (S κ μ : M) : Prop :=
  (∀ α : M, MemZ α κ → ∃ A : M, PairInZ S α A) ∧
  (∀ α A₁ A₂ : M, MemZ α κ → PairInZ S α A₁ → PairInZ S α A₂ → A₁ = A₂) ∧
  (∀ α A : M, MemZ α κ → PairInZ S α A → IsStationaryZ A μ ∧ ∀ β : M, MemZ β A → IsCofOmegaZ β) ∧
  (∀ α₁ α₂ A₁ A₂ : M, MemZ α₁ κ → MemZ α₂ κ → α₁ ≠ α₂ →
    PairInZ S α₁ A₁ → PairInZ S α₂ A₂ → ∀ β : M, ¬ (MemZ β A₁ ∧ MemZ β A₂)) ∧
  (∀ β : M, MemZ β μ → IsCofOmegaZ β → ∃ α A : M, MemZ α κ ∧ PairInZ S α A ∧ MemZ β A)

end StationaryZFC

end KunenZF



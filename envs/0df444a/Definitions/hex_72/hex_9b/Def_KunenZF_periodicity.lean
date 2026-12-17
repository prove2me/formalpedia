-- Prove2me | Definitions.hex_72.hex_9b.Def_KunenZF_periodicity
-- name    : KunenZF_periodicity
-- status  : Definition
-- author  : @teargosling
-- created : 2026-12-17T07:13:28.943571+00:00
-- url     : https://prove2.me/theorems/729b0498-55df-5f39-94cb-aac5bb134fd4
-- title:
--   Quine-Rosser flat pairing, even ordinals, and Lindenbaum numbers in pure $\mathrm{ZF}$
-- statement:
--   Defines Quine-Rosser flat pairing, coded families, even ordinals, partial surjections, and Lindenbaum numbers semantically on first-order models of pure $\{\in\}$-set theory (`ContinuumHypothesis.setLang.Structure M`), extending `Definitions.Def_KunenZF_critical`.
--
--   Specifically, the module defines:
--
--   1. Finite ordinals and Quine-Rosser flat pairing: `IsFinOrdZ` (ordinals whose elements and self are zero or successors), the shift map `IsQRShiftZ` ($s(n) = n + 1$ on finite ordinals and $s(a) = a$ otherwise), the disjoint tags `IsQRF0Z` ($f_0(x) = s[x]$) and `IsQRF1Z` ($f_1(x) = s[x] \cup \{\emptyset\}$), and the flat ordered pair `IsFlatPairZ` ($\lceil x, y \rceil = f_0[x] \cup f_1[y]$), following Definition 3.4 of Goldberg and Schlutzenberg (2020).
--   2. Coded sections and families: `InFlatSecZ` ($y \in (a)_x$), `IsFlatSecZ` ($s = (a)_x = \{y \mid \lceil x, y \rceil \in a\}$), and `InFlatFamZ` ($c \in (a \mid b) = \{(a)_x \mid x \in b\}$), following Definition 3.5 of Goldberg and Schlutzenberg (2020).
--   3. Even ordinals: `IsEvenOrdZ` ($\varepsilon = \eta + 2n$ for a limit or empty ordinal $\eta$ and finite ordinal $n$).
--   4. Partial surjections and Lindenbaum numbers: `IsPartSurjZ` ($q : X \rightharpoonup \beta$) and `IsThetaZ` ($\Theta(X)$, the least ordinal admitting no partial surjection from $X$; in Goldberg's notation, $\theta_{\alpha+1} = \Theta(V_\alpha)$).
--
--   **Formalization Note:** All predicates are stated purely over `ContinuumHypothesis.setLang.Structure M` with no Axiom of Choice and no internal satisfaction predicate.
-- source:
--   Gabriel Goldberg and Farmer Schlutzenberg, Periodicity in the cumulative hierarchy, 2020, arXiv:2006.01103v2, Section 3.2-3.3, Definitions 3.4-3.7, pp. 11-13, https://arxiv.org/abs/2006.01103; Gabriel Goldberg, Even ordinals and the Kunen inconsistency, 2020, arXiv:2006.01084, Definition 2.9, p. 8, https://arxiv.org/abs/2006.01084.

import Mathlib.ModelTheory.Semantics
import Definitions.hex_6d.hex_3c.Def_CH_SetTheoryLanguage
import Definitions.hex_b7.hex_75.Def_KunenZF_language
import Definitions.hex_12.hex_91.Def_KunenZF_theory
import Definitions.hex_af.hex_5a.Def_KunenZF_stationary
import Definitions.hex_b0.hex_75.Def_KunenZF_critical

universe u

open FirstOrder FirstOrder.Language

namespace KunenZF

section PeriodicitySemantics

variable {M : Type u} [ContinuumHypothesis.setLang.Structure M]

/-- `n` is a finite ordinal in `M`: an ordinal such that every `m ≤ n` is either empty or a successor. -/
def IsFinOrdZ (n : M) : Prop :=
  IsOrdZ n ∧ ∀ m : M, (MemZ m n ∨ m = n) → IsEmpZ m ∨ ∃ k : M, IsSuccZ m k

/-- Quine-Rosser shift map `s(a) = b`: `s(n) = n + 1` for finite ordinals `n`, and `s(a) = a` otherwise. -/
def IsQRShiftZ (a b : M) : Prop :=
  (IsFinOrdZ a ∧ IsSuccZ b a) ∨ (¬ IsFinOrdZ a ∧ b = a)

/-- First Quine-Rosser tag `f₀(x) = s[x]` (never contains the empty set). -/
def IsQRF0Z (x y : M) : Prop :=
  ∀ u : M, MemZ u y ↔ ∃ z : M, MemZ z x ∧ IsQRShiftZ z u

/-- Second Quine-Rosser tag `f₁(x) = s[x] ∪ {∅}` (always contains the empty set). -/
def IsQRF1Z (x y : M) : Prop :=
  ∀ u : M, MemZ u y ↔ IsEmpZ u ∨ ∃ z : M, MemZ z x ∧ IsQRShiftZ z u

/-- Quine-Rosser flat ordered pair `p = ⌈x, y⌉ = f₀[x] ∪ f₁[y]` (Goldberg-Schlutzenberg 2020,
Definition 3.4), a parameter-free `Σ₀`-definable bijection `V_α × V_α → V_α` for every infinite `α`. -/
def IsFlatPairZ (p x y : M) : Prop :=
  ∀ u : M, MemZ u p ↔ (∃ a : M, MemZ a x ∧ IsQRF0Z a u) ∨ (∃ b : M, MemZ b y ∧ IsQRF1Z b u)

/-- `y` belongs to the flat section `(a)_x = {y | ⌈x, y⌉ ∈ a}`. -/
def InFlatSecZ (a x y : M) : Prop :=
  ∃ p : M, IsFlatPairZ p x y ∧ MemZ p a

/-- `s` is the flat section `(a)_x = {y | ⌈x, y⌉ ∈ a}` (Goldberg-Schlutzenberg 2020, Definition 3.5). -/
def IsFlatSecZ (a x s : M) : Prop :=
  ∀ y : M, MemZ y s ↔ InFlatSecZ a x y

/-- `c` belongs to the coded family `(a | b) = {(a)_x | x ∈ b}` (Goldberg-Schlutzenberg 2020,
Definition 3.5). -/
def InFlatFamZ (a b c : M) : Prop :=
  ∃ x : M, MemZ x b ∧ IsFlatSecZ a x c

/-- `ε` is an even ordinal in `M`: `ε = η + 2n` for a limit or zero ordinal `η` and finite ordinal `n`. -/
def IsEvenOrdZ (ε : M) : Prop :=
  IsOrdZ ε ∧
  ∃ η n h : M,
    IsOrdZ η ∧
    (IsEmpZ η ∨ ∀ τ : M, MemZ τ η → ∃ t : M, IsSuccZ t τ ∧ MemZ t η) ∧
    IsFinOrdZ n ∧
    (∀ k a₁ a₂ : M, (MemZ k n ∨ k = n) → PairInZ h k a₁ → PairInZ h k a₂ → a₁ = a₂) ∧
    (∀ e : M, IsEmpZ e → PairInZ h e η) ∧
    (∀ k sk a b c : M, MemZ k n → IsSuccZ sk k → PairInZ h k a → IsSuccZ b a → IsSuccZ c b →
      PairInZ h sk c) ∧
    PairInZ h n ε

/-- `q` is a partial surjection from `X` onto `β`: single-valued on `X` and surjective onto `β`. -/
def IsPartSurjZ (q X β : M) : Prop :=
  (∀ x y₁ y₂ : M, MemZ x X → PairInZ q x y₁ → PairInZ q x y₂ → y₁ = y₂) ∧
  (∀ ξ : M, MemZ ξ β → ∃ x : M, MemZ x X ∧ PairInZ q x ξ)

/-- `t` is the Lindenbaum number `Θ(X)` in `M`: the least ordinal admitting no partial surjection
from `X`. In Goldberg's notation (`arXiv:2006.01084`, Definition 2.9), `θ_{α + 1} = Θ(V_α)`. -/
def IsThetaZ (t X : M) : Prop :=
  IsOrdZ t ∧ (¬ ∃ q : M, IsPartSurjZ q X t) ∧ ∀ β : M, MemZ β t → ∃ q : M, IsPartSurjZ q X β

end PeriodicitySemantics

end KunenZF



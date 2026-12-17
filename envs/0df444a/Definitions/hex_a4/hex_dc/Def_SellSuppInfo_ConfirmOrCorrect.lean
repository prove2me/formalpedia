-- Prove2me | Definitions.hex_a4.hex_dc.Def_SellSuppInfo_ConfirmOrCorrect
-- name    : SellSuppInfo_ConfirmOrCorrect
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:28:44.334426+00:00
-- url     : https://prove2.me/theorems/a4dca7fe-49af-5cbd-b08c-65858279d42e
-- title:
--   The events R(π), W(π), W_a(π), confirm-or-correct signals C(π) and matching utility
-- statement:
--   Fix an interim-action selection $a(\cdot)$. For a signal $\pi$ (pp. 16–17):
--   - $R(\pi)=\{(\omega,x):a(s_\pi(\omega,x))=a^*(\omega)\}$, where $s_\pi(\omega,x)$ is the message of $\pi$ containing $(\omega,x)$; $W(\pi)$ is its complement; $W_b(\pi)=\{(\omega,x)\in W(\pi):a^*(\omega)=b\}$.
--   - The **confirm-or-correct signals** $C(\pi)$ are the signals $(\{R(\pi)\}\cup P)\setminus\{\emptyset\}$ where $P$ is a finite partition of $W(\pi)$ into nonempty measurable sets; if $|A|=2$ the partition is arbitrary, otherwise it must refine $\{W_b(\pi)\}_{b\in A}$.
--
--   **Definition 2** (p. 17). The decision maker has **matching utility** if $u(a,\omega)=u(a',\omega)$ for every $\omega$ and all $a,a'\in A\setminus\{a^*(\omega)\}$.
--
--   **Formalization Note** For $|A|=1$, which the paper's two cases do not cover, $W(\pi)=\emptyset$ and both readings give $C(\pi)=\{\{R(\pi)\}\}$.
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Section 4.1, pp. 16–17, Definition 2

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model

namespace SellSuppInfo

/-!
# The events `R(π)`, `W(π)`, `W_a(π)`, confirm-or-correct signals and matching utility

Skënderaj, *Selling Supplemental Information*, arXiv:2511.14103v3, Section 4.1:
`R(π)`, `W(π)` (p. 16), `W_a(π)` and `C(π)` (pp. 16–17), Definition 2 (matching utility, p. 17).

**Formalization Note.**
* Every object depends on the interim-action selection `a : Set (Ω × [0,1]) → A`
  (`a(s) ∈ A*(s)`, p. 16: "we can choose an arbitrary action from the set of optimal actions
  `A*(s)` for every message `s`"); the theorems quantify over every selection
  (`IsInterimSelection`).
* `sπ(ω, x)` is the message of `π` containing `(ω, x)`; so `(ω, x) ∈ R(π)` iff the message
  `s ∈ π` containing it has `a(s) = a*(ω)`.
* `C(π)` is defined by cases as on pp. 16–17: if `|A| = 2` the partition `P` of `W(π)` is an
  arbitrary finite partition into nonempty measurable sets; otherwise it must refine
  `{W_a(π)}_{a∈A}` (every part lies in one `W_a(π)`). For `|A| = 1` (not covered by the paper's
  split) `W(π) = ∅`, `P = ∅`, and both readings give `C(π) = {{R(π)}}`.
* The signal `({R(π)} ∪ P) \ {∅}` is `σ` with `σ.msgs = ({R(π)} ∪ P) \ {∅}` as sets of messages.
-/

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

/-- `R(π) = {(ω, x) : a(sπ(ω, x)) = a*(ω)}` (p. 16): the event on which `π` induces the
optimal action. -/
def Revent (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A) (π : Signal Ω) :
    Set (Ω × unitInterval) :=
  {p | ∃ s ∈ π.msgs, p ∈ s ∧ a s = D.aStar p.1}

/-- `W(π) = (Ω × [0,1]) \ R(π)` (p. 16). -/
def Wevent (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A) (π : Signal Ω) :
    Set (Ω × unitInterval) :=
  (Revent D a π)ᶜ

/-- `W_b(π) = {(ω, x) ∈ W(π) : a*(ω) = b}` (p. 17). -/
def WeventAt (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A) (π : Signal Ω) (b : A) :
    Set (Ω × unitInterval) :=
  {p | p ∈ Wevent D a π ∧ D.aStar p.1 = b}

/-- `σ ∈ C(π)`, the confirm-or-correct signals of `π` (pp. 16–17):
`σ = ({R(π)} ∪ P) \ {∅}` for a finite partition `P` of `W(π)` into nonempty measurable sets,
which must refine `{W_b(π)}_{b∈A}` unless `|A| = 2`. -/
def IsConfirmOrCorrect (D : DecisionProblem Ω A) (a : Set (Ω × unitInterval) → A)
    (π σ : Signal Ω) : Prop :=
  ∃ P : Finset (Set (Ω × unitInterval)), IsPartitionOf P (Wevent D a π) ∧
    (Fintype.card A = 2 ∨ ∀ p ∈ P, ∃ b : A, p ⊆ WeventAt D a π b) ∧
    (σ.msgs : Set (Set (Ω × unitInterval))) =
      (insert (Revent D a π) (P : Set (Set (Ω × unitInterval)))) \ {∅}

/-- Definition 2 (p. 17): matching utility, `u(a, ω) = u(a', ω)` for every state `ω` and all
`a, a' ∈ A \ {a*(ω)}`, eq. (11). -/
def MatchingUtility (D : DecisionProblem Ω A) : Prop :=
  ∀ ω a a', a ≠ D.aStar ω → a' ≠ D.aStar ω → D.u a ω = D.u a' ω

end SellSuppInfo



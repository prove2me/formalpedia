-- Prove2me | Definitions.hex_f7.hex_c9.Def_FillingPositions_Shrinking
-- name    : FillingPositions_Shrinking
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:41.828685+00:00
-- url     : https://prove2.me/theorems/f7c904c5-1c5c-581b-b5f9-47a4041b3be0
-- title:
--   Allocation upgrade, allocation shrinking, achievability and the lottery π (Appendix A.10)
-- statement:
--   1. An **allocation upgrade** replaces each type's lottery by one that is nonnegative, ex-post IR, has the same total probability and first-order stochastically dominates it: $\sum_{k\ge m}a'(x_k;\theta_i)\ge\sum_{k\ge m}a(x_k;\theta_i)$ for all $m$ (the identity is a trivial upgrade, so any subset of types may be upgraded).
--   2. **Equalizing chances for $x$**: $\tilde a(x;\theta)=\sum_{\theta'\le x}a(x;\theta')f(\theta')/F(x)$ for $\theta\le x$, $0$ for $\theta>x$, other positions unchanged. **Allocation shrinking** equalizes every position.
--   3. **Allocation shrinking is achievable** if for every feasible $a$ some upgrade $a'$ of $a$ has a feasible shrinking.
--   4. With $q_k=g(x_k)/(DF(x_k))$, the lottery **$\pi$**: $\pi(x_k)=q_k$ for $k>\underline k$, $\pi(x_{\underline k})=\min\{q_{\underline k},1-\sum_{k'>\underline k}q_{k'}\}$, $0$ below, where $\underline k$ is the least $k'$ with $\sum_{k>k'}q_k\le1\le\sum_{k\ge k'}q_k$, or $0$ if there is none.
--
--   **Formalization Note** The upgrade is informal in print ("odds of worse positions are swapped for odds of better positions"); the reading above is used. The printed $\underline k:=\min(\{\dots\}\cup\{0\})$ is always $0$ (a typo); with the repair $\pi(x_k)=\min\{q_k,1-Q_k\}$ as in Corollary 1. The printed sums run to $n-1$, i.e. $N-1$.
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Appendix A.10, pp. 44–45

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model

namespace FillingPositions

/-!
# Allocation upgrade, allocation shrinking, achievability and the lottery `π` (Appendix A.10)

Honarvar, Krysta and Tang, *Filling Positions Without Transfers*, arXiv:2602.10428v1,
Appendix A.10, pp. 44–45.

1. *Allocation upgrade* for type `θ`: an FOSD shift of type `θ`'s lottery.
2. *Equalizing chances* for position `x`:
   `ã(x'; θ) = a(x'; θ)` if `x' ≠ x`; `Σ_{θ' ≤ x} a(x; θ') f(θ') / F(x)` if `x' = x`, `θ ≤ x`;
   `0` otherwise. Equalizing chances for all positions is *allocation shrinking*; an upgrade
   (of any types) followed by shrinking is an *upgraded allocation shrinking*. Allocation
   shrinking is *achievable* if from any feasible allocation some upgraded allocation shrinking
   is feasible.
3. The common lottery `π(x_k) = g(x_k)/(D F(x_k))` for `k > k̲`,
   `min{g(x_k)/(D F(x_k)), 1 − Σ_{k' > k} g(x_{k'})/(D F(x_{k'}))}` for `k = k̲`, `0` otherwise.

**Formalization Note.**
* The upgrade is informal in print; it is read as: for every type `θ_i`, the new lottery is
  nonnegative, keeps Ex-Post IR (`a'(x_k; θ_i) = 0` for `k < i`), has the same total
  `Σ_k a'(x_k; θ_i) = Σ_k a(x_k; θ_i)` ("odds of worse positions are swapped for odds of better
  positions"), and first-order stochastically dominates the old one
  (`Σ_{k ≥ m} a'(x_k; θ_i) ≥ Σ_{k ≥ m} a(x_k; θ_i)` for every `m`). Types that are not upgraded
  keep their lottery, which is the trivial ("measure 0", p. 45) upgrade, so "upgrade any subset
  of types" is "every type gets some upgrade".
* Equalizing at different positions changes different columns, so the operations commute and
  `shrink` equalizes column `k` at position `k`.
* The printed `k̲ := min({k' : Σ_{k > k'} q_k ≤ 1 ≤ Σ_{k ≥ k'} q_k} ∪ {0})` is always `0`
  (a typo; it would make `π` ignore the budget). `k̲` is the least element of that set when
  it is nonempty, and `0` otherwise; then `π(x_k) = min{q_k, 1 − Q_k}` of Corollary 1. The `n` in
  the printed sums is `N`.
-/

open Finset

/-- `a'` is an allocation upgrade of `a` (every type's lottery is replaced by a mass-preserving,
ex-post IR, first-order stochastically dominating one; the identity is allowed). -/
def IsUpgradeOf {N : ℕ} (a' a : Mechanism N) : Prop :=
  ∀ i : Fin N, (∀ k, 0 ≤ a' i k) ∧ (∀ k, k < i → a' i k = 0) ∧
    ∑ k, a' i k = ∑ k, a i k ∧ ∀ m : Fin N, ∑ k ∈ Ici m, a i k ≤ ∑ k ∈ Ici m, a' i k

/-- Equalizing chances for position `x` (p. 45). -/
noncomputable def equalizeAt {N : ℕ} (f : Fin N → ℝ) (a : Mechanism N) (x : Fin N) :
    Mechanism N :=
  fun i k =>
    if k ≠ x then a i k
    else if i ≤ x then (∑ j ∈ Iic x, a j x * f j) / cdf f x
    else 0

/-- Allocation shrinking: equalize chances at every position (p. 45). Column `k` is the
column `k` of `equalizeAt f a k`. -/
noncomputable def shrink {N : ℕ} (f : Fin N → ℝ) (a : Mechanism N) : Mechanism N :=
  fun i k => equalizeAt f a k i k

/-- Allocation shrinking is achievable (p. 45): from every feasible allocation some upgraded
allocation shrinking is feasible. -/
def ShrinkingAchievable {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) : Prop :=
  ∀ a : Mechanism N, IsFeasible f g D a →
    ∃ a' : Mechanism N, IsUpgradeOf a' a ∧ IsFeasible f g D (shrink f a')

/-- `q_k = g(x_k) / (D F(x_k))`. -/
noncomputable def fillShare {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) (k : Fin N) : ℝ :=
  g k / (D * cdf f k)

/-- The index `k̲` (p. 45, typo repaired): the least `k'` with
`Σ_{k > k'} q_k ≤ 1 ≤ Σ_{k ≥ k'} q_k`, or `0` if there is none. -/
noncomputable def piCutoff {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) : ℕ :=
  let S := univ.filter (fun k' : Fin N =>
    ∑ k ∈ Ioi k', fillShare f g D k ≤ 1 ∧ 1 ≤ ∑ k ∈ Ici k', fillShare f g D k)
  if h : S.Nonempty then (S.min' h : ℕ) else 0

/-- The common lottery `π` of Appendix A.10 (p. 45). -/
noncomputable def piLottery {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) (k : Fin N) : ℝ :=
  if piCutoff f g D < (k : ℕ) then fillShare f g D k
  else if (k : ℕ) = piCutoff f g D then
    min (fillShare f g D k) (1 - ∑ k' ∈ Ioi k, fillShare f g D k')
  else 0

end FillingPositions



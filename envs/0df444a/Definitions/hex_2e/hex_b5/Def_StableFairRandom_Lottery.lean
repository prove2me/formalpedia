-- Prove2me | Definitions.hex_2e.hex_b5.Def_StableFairRandom_Lottery
-- name    : StableFairRandom_Lottery
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:36:09.681079+00:00
-- url     : https://prove2.me/theorems/2eb5d746-6cd9-570e-a26b-280d8913ed51
-- title:
--   Lotteries over integer vectors and optimal decompositions $\Lambda_f(z)$
-- statement:
--   1. A **lottery** on a set $B$ (p. 6, $\Delta(B)$): a finitely supported probability distribution, i.e. nonnegative weights $\lambda_b$ with $\sum_b\lambda_b=1$; its support is $\{b:\lambda_b>0\}$.
--   2. The mean $\sum_t\lambda_t t$ of a lottery over integer vectors, and the expected value $\sum_t\lambda_t f(t)$ (computed in the extended reals).
--   3. $\mathrm{conv}(\mathrm{dom} f)$, the convex hull of the effective domain in $\mathbb R^E$.
--   4. **Optimal decompositions** (Appendix B, p. 30): for $Q=\{0,\dots,q\}^E$,
--   $$\Lambda_f(z)=\Big\{\lambda\in\Delta(Q): \mathrm{supp}\,\lambda\subseteq\mathrm{dom} f,\ \sum_t\lambda_t t=z,\ \sum_{t\in\mathrm{dom} f}\lambda_t f(t)=\bar f(z)\Big\}.$$
--
--   **Formalization Note** Lotteries are `Finsupp`s with real weights. $\Lambda_f(z)$ is written for every $z$; off $\mathrm{conv}(\mathrm{dom} f)$ it is empty, as no lottery on $\mathrm{dom} f$ has mean $z$ there.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Section 2.3 (p. 6) and Appendix B (p. 30)

import Mathlib
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice

/-!
# Lotteries over integer vectors and optimal decompositions `Λ_f(z)`

Imamura and Kawase, arXiv:2606.18574v2, Section 2.3 (p. 6: `Δ(B)`, lotteries, means) and
Appendix B (p. 30: `Λ_f(z)`).
-/

namespace StableFairRandom

open ConstrainedTrading

/-- `ℝ ∪ {−∞}` (`WithBot ℝ`) inside `EReal`: `⊥ ↦ ⊥`, `r ↦ r` (as in
`ConstrainedTrading.repValue`). -/
noncomputable def wbToEReal : WithBot ℝ → EReal :=
  WithBot.recBotCoe (⊥ : EReal) (fun r : ℝ => (r : EReal))

/-- A **lottery**: a finitely supported probability distribution, `λ ∈ Δ(B)` (p. 6):
nonnegative weights summing to one. Its support is `lam.support = {b : λ_b > 0}`. -/
def IsDistribution {α : Type*} (lam : α →₀ ℝ) : Prop :=
  (∀ a, 0 ≤ lam a) ∧ (lam.sum fun _ w => w) = 1

/-- The real vector of an integer vector. -/
def intToReal {E : Type*} (t : E → ℤ) : E → ℝ := fun e => (t e : ℝ)

/-- `conv(dom h)`, the convex hull of the effective domain, as a subset of `ℝ^E`. -/
def convDom {E : Type*} (h : (E → ℤ) → WithBot ℝ) : Set (E → ℝ) :=
  convexHull ℝ (intToReal '' {t | h t ≠ ⊥})

/-- The mean `Σ_t λ_t t` of a lottery over integer vectors. -/
noncomputable def lotteryMean {E : Type*} (lam : (E → ℤ) →₀ ℝ) : E → ℝ :=
  fun e => lam.sum fun t w => w * (t e : ℝ)

/-- The expected value `Σ_t λ_t f(t)` of a lottery, computed in `EReal`. -/
noncomputable def lotteryValue {α : Type*} (f : α → WithBot ℝ) (lam : α →₀ ℝ) : EReal :=
  lam.sum fun t w => ((w : ℝ) : EReal) * wbToEReal (f t)

/-- **Optimal decompositions** (Appendix B, p. 30): for `Q = {0,…,q}^E`,
`Λ_f(z) = {λ ∈ Δ(Q) : supp λ ⊆ dom f, Σ_t λ_t t = z, Σ_{t ∈ dom f} λ_t f(t) = f̄(z)}`.

**Formalization Note.** The paper defines `Λ_f(z)` for `z ∈ conv(dom f)`; the set is written
here for every `z` (it is empty off `conv(dom f)`, since then no lottery on `dom f` has mean
`z`). `f̄` is `ConstrainedTrading.concaveExt f`. -/
def optimalDecomps (q : ℕ) {E : Type*} (f : (E → ℤ) → WithBot ℝ) (z : E → ℝ) :
    Set ((E → ℤ) →₀ ℝ) :=
  {lam | IsDistribution lam ∧ (∀ t ∈ lam.support, InBox q t) ∧
    (∀ t ∈ lam.support, f t ≠ ⊥) ∧ lotteryMean lam = z ∧
    lotteryValue f lam = concaveExt f z}

end StableFairRandom



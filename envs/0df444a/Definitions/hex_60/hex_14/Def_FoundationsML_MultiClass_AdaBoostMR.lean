-- Prove2me | Definitions.hex_60.hex_14.Def_FoundationsML_MultiClass_AdaBoostMR
-- name    : FoundationsML_MultiClass_AdaBoostMR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T05:13:06.114706+00:00
-- url     : https://prove2.me/theorems/6014aca9-95e2-4944-bbe6-c1bf69a29695
-- title:
--   AdaBoost.MR: pair distributions, $\epsilon_t^\pm$, ensemble and pairwise error
-- statement:
--   Definitions for the AdaBoost.MR algorithm of Exercise 9.4, in the mono-label setting with $k+1$ classes and base hypotheses $h_t:\mathcal X\times[k+1]\to\{-1,+1\}$.
--
--   A *pair* $p=(i,j)$ stands for the training point $x_i$ together with a wrong label $l\ne y_i$, the $j$-th label different from $y_i$. There are $mk$ pairs.
--
--   1. **`MRDelta`**: $\Delta(p)=g(x_i,y_i)-g(x_i,l)$, the pairwise difference of a score function $g$.
--   2. **`MRWeighted`**: the $D$-weight of the pairs with $\Delta(p)=s$.
--   3. **`MRDist`**: the distribution over pairs maintained by AdaBoost.MR. It is uniform, $D_1(p)=\frac1{mk}$, and then
--   $$
--   D_{t+1}(p)=\frac{D_t(p)\exp(-\alpha_t\Delta_t(p))}{Z_t},\qquad \alpha_t=\tfrac14\log\frac{\epsilon_t^+}{\epsilon_t^-},\qquad Z_t=\epsilon_t^0+2\sqrt{\epsilon_t^+\epsilon_t^-},
--   $$
--   where $\Delta_t$ is computed with $h_t$ and $\epsilon_t^{+},\epsilon_t^{-},\epsilon_t^{0}$ are the $D_t$-weights of the pairs with $\Delta_t=2,-2,0$.
--   4. **`MREpsPlus`, `MREpsMinus`**: $\epsilon_t^+$ and $\epsilon_t^-$.
--   5. **`MREnsemble`**: the returned score function $f_T=\sum_t\alpha_th_t$.
--   6. **`MRPairError`**: the empirical pairwise error $\frac1{mk}\sum_{i}\sum_{l\ne y_i}\mathbf 1[f(x_i,y_i)-f(x_i,l)\le0]$.
--
--   The step $\alpha_t$ is the exact coordinate-descent step on the objective $F$ of (9.26), as shown by `FoundationsML.MultiClass.adaboost_mr_coordinate_descent_step`.
--
--   **Formalization Note** Classes are `Fin (k+1)`; the wrong label of pair $(i,j)$ is `(y i).succAbove j`; `h t` is the book's $h_{t+1}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Chapter 9, Exercise 9.4 (objective (9.26) and part (c)), p. 238

import Mathlib

namespace FoundationsML.MultiClass

/-- AdaBoost.MR (Mohri–Rostamizadeh–Talwalkar, Foundations of Machine Learning, 2nd ed.,
Exercise 9.4, p. 238), mono-label with `k + 1` classes. A pair `p = (i, j)` stands for the
example `x_i` together with the wrong label `l = (y i).succAbove j ≠ y i`.
`MRDelta S y g p = g(x_i, y_i) − g(x_i, l)`. -/
def MRDelta {X : Type*} {m k : ℕ} (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (g : X × Fin (k + 1) → ℝ) (p : Fin m × Fin k) : ℝ :=
  g (S p.1, y p.1) - g (S p.1, (y p.1).succAbove p.2)

/-- Weight under `D` of the pairs whose difference `MRDelta` equals `s`. -/
noncomputable def MRWeighted {X : Type*} {m k : ℕ} (D : Fin m × Fin k → ℝ) (S : Fin m → X)
    (y : Fin m → Fin (k + 1)) (g : X × Fin (k + 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ p, D p * (if MRDelta S y g p = s then (1 : ℝ) else 0)

/-- The AdaBoost.MR distribution over the `m k` pairs: uniform at round `0`, then
`D_{t+1}(p) = D_t(p) exp(−α_t Δ_t(p)) / Z_t` with `α_t = (1/4) log(ε_t^+/ε_t^-)`,
`ε_t^± = D_t[Δ_t = ±2]`, `ε_t^0 = D_t[Δ_t = 0]`, `Z_t = ε_t^0 + 2 sqrt(ε_t^+ ε_t^-)`. -/
noncomputable def MRDist {X : Type*} {m k : ℕ} (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (h : ℕ → X × Fin (k + 1) → ℝ) : ℕ → Fin m × Fin k → ℝ
  | 0 => fun _ => 1 / ((m : ℝ) * k)
  | t + 1 => fun p =>
      let D := MRDist S y h t
      let εp := MRWeighted D S y (h t) 2
      let εm := MRWeighted D S y (h t) (-2)
      let ε0 := MRWeighted D S y (h t) 0
      D p * Real.exp (-((1 / 4) * Real.log (εp / εm)) * MRDelta S y (h t) p) /
        (ε0 + 2 * Real.sqrt (εp * εm))

/-- `ε_t^+`: weight of the pairs ranked correctly by `h_t` (`Δ_t = 2`). -/
noncomputable def MREpsPlus {X : Type*} {m k : ℕ} (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (h : ℕ → X × Fin (k + 1) → ℝ) (t : ℕ) : ℝ :=
  MRWeighted (MRDist S y h t) S y (h t) 2

/-- `ε_t^-`: weight of the pairs misranked by `h_t` (`Δ_t = −2`). -/
noncomputable def MREpsMinus {X : Type*} {m k : ℕ} (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (h : ℕ → X × Fin (k + 1) → ℝ) (t : ℕ) : ℝ :=
  MRWeighted (MRDist S y h t) S y (h t) (-2)

/-- The score function `f_T = ∑_{t<T} α_t h_t` returned by AdaBoost.MR. -/
noncomputable def MREnsemble {X : Type*} {m k : ℕ} (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (h : ℕ → X × Fin (k + 1) → ℝ) (T : ℕ) : X × Fin (k + 1) → ℝ :=
  fun z => ∑ t ∈ Finset.range T,
    (1 / 4) * Real.log (MREpsPlus S y h t / MREpsMinus S y h t) * h t z

/-- Empirical pairwise (ranking) error of a score function `f`: the fraction of the `m k`
pairs `(x_i, l)`, `l ≠ y_i`, with `f(x_i, y_i) − f(x_i, l) ≤ 0`. -/
noncomputable def MRPairError {X : Type*} {m k : ℕ} (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (f : X × Fin (k + 1) → ℝ) : ℝ :=
  (1 / ((m : ℝ) * k)) * ∑ p : Fin m × Fin k,
    (if f (S p.1, y p.1) - f (S p.1, (y p.1).succAbove p.2) ≤ 0 then (1 : ℝ) else 0)

end FoundationsML.MultiClass



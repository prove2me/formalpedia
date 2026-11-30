-- Prove2me | Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH
-- name    : FoundationsML_MultiClass_AdaBoostMH
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T03:14:07.271569+00:00
-- url     : https://prove2.me/theorems/9d3de372-807e-4963-9383-59b0239a2159
-- title:
--   AdaBoost.MH: distributions $D_t$, errors $\epsilon_t$, ensemble $f_T$, Hamming error
-- statement:
--   Definitions for the AdaBoost.MH algorithm of Figure 9.1, for multi-label classification with $k$ labels.
--
--   Let $S=(x_1,\dots,x_m)$ be a sample with multi-labels $y_i\in\{-1,+1\}^k$, and let $h_1,h_2,\dots:\mathcal X\times[k]\to\{-1,+1\}$ be the base classifiers selected in successive rounds. AdaBoost.MH maintains a distribution $D_t$ over the $mk$ pairs $(i,l)\in[m]\times[k]$:
--
--   1. **`MHDist`**: $D_1(i,l)=\frac1{mk}$ and
--   $$
--   D_{t+1}(i,l)=\frac{D_t(i,l)\exp\big(-\alpha_t\,y_i[l]\,h_t(x_i,l)\big)}{Z_t},
--   $$
--   where $\alpha_t=\frac12\log\frac{1-\epsilon_t}{\epsilon_t}$ and $Z_t=2\sqrt{\epsilon_t(1-\epsilon_t)}$;
--   2. **`MHEpsilon`**: the weighted error $\epsilon_t=\mathbb P_{(i,l)\sim D_t}[h_t(x_i,l)\ne y_i[l]]$;
--   3. **`MHEnsemble`**: the returned score function $f_T=\sum_{t=1}^T\alpha_th_t$ on $\mathcal X\times[k]$;
--   4. **`HammingError`**: the empirical multi-label Hamming error of a score function $f$,
--   $$
--   \frac1{mk}\sum_{i=1}^m\sum_{l=1}^k\mathbf 1\big[y_i[l]\,f(x_i,l)\le0\big].
--   $$
--
--   These definitions reuse the AdaBoost coefficient $\alpha(\epsilon)$ and normalizer $Z(\epsilon)$ of Chapter 7 (`FoundationsML.Boosting.AdaBoostAlpha`, `AdaBoostNormalizer`).
--
--   **Formalization Note** Round indices start at $0$ in Lean: `MHDist S Y h t` is the book's $D_{t+1}$ and `h t` is the book's $h_{t+1}$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Figure 9.1 (AdaBoost.MH), p. 223

import Mathlib
import Definitions.hex_16.hex_66.Def_FoundationsML_Boosting_AdaBoostAlpha
import Definitions.hex_1b.hex_f1.Def_FoundationsML_Boosting_AdaBoostNormalizer

namespace FoundationsML.MultiClass

open FoundationsML.Boosting

/-- AdaBoost.MH (Mohri–Rostamizadeh–Talwalkar, Foundations of Machine Learning, 2nd ed.,
Figure 9.1, p. 223). Sample `S : Fin m → X`, multi-labels `Y : Fin m → Fin k → ℝ` (values ±1),
base classifiers `h : ℕ → X × Fin k → ℝ`. `MHDist S Y h t` is the distribution `D_{t+1}` over
pairs `(i, l)`: uniform `1/(mk)` at `t = 0`, then
`D_{t+1}(i,l) = D_t(i,l) exp(-α_t Y_i[l] h_t(x_i,l)) / Z_t`. -/
noncomputable def MHDist {X : Type*} {m k : ℕ} (S : Fin m → X) (Y : Fin m → Fin k → ℝ)
    (h : ℕ → X × Fin k → ℝ) : ℕ → Fin m × Fin k → ℝ
  | 0 => fun _ => 1 / ((m : ℝ) * k)
  | t + 1 => fun p =>
      let D := MHDist S Y h t
      let ε := ∑ q : Fin m × Fin k, D q * (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1)
      D p * Real.exp (-AdaBoostAlpha ε * Y p.1 p.2 * h t (S p.1, p.2)) / AdaBoostNormalizer ε

/-- The weighted error `ε_t = P_{(i,l)∼D_t}[h_t(x_i,l) ≠ y_i[l]]` of AdaBoost.MH at round `t`. -/
noncomputable def MHEpsilon {X : Type*} {m k : ℕ} (S : Fin m → X) (Y : Fin m → Fin k → ℝ)
    (h : ℕ → X × Fin k → ℝ) (t : ℕ) : ℝ :=
  ∑ q : Fin m × Fin k, MHDist S Y h t q * (if h t (S q.1, q.2) = Y q.1 q.2 then 0 else 1)

/-- The score function `f_T = ∑_{t<T} α_t h_t` returned by AdaBoost.MH after `T` rounds. -/
noncomputable def MHEnsemble {X : Type*} {m k : ℕ} (S : Fin m → X) (Y : Fin m → Fin k → ℝ)
    (h : ℕ → X × Fin k → ℝ) (T : ℕ) : X × Fin k → ℝ :=
  fun z => ∑ t ∈ Finset.range T, AdaBoostAlpha (MHEpsilon S Y h t) * h t z

/-- Empirical multi-label Hamming error of a score function `f : X × Fin k → ℝ`:
`(1/(mk)) ∑_{i,l} 1[y_i[l] f(x_i,l) ≤ 0]`. -/
noncomputable def HammingError {X : Type*} {m k : ℕ} (S : Fin m → X) (Y : Fin m → Fin k → ℝ)
    (f : X × Fin k → ℝ) : ℝ :=
  (1 / ((m : ℝ) * k)) * ∑ q : Fin m × Fin k, (if Y q.1 q.2 * f (S q.1, q.2) ≤ 0 then (1 : ℝ) else 0)

end FoundationsML.MultiClass



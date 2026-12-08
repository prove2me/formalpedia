-- Prove2me | Definitions.hex_07.hex_6e.Def_PurifMetrology_asymUnbiased
-- name    : PurifMetrology_asymUnbiased
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:29.602162+00:00
-- url     : https://prove2.me/theorems/076ef99e-699c-5c9b-b470-cfb562749429
-- title:
--   Ref. [55] — asymptotically unbiased estimators
-- statement:
--   A sequence of estimators θ̂(n) (n copies) is asymptotically unbiased on Θ if for every θ ∈ Θ, lim_{n→∞} E_θ[θ̂(n)] = θ, where E_θ is the expectation when the true value is θ.
-- source:
--   arXiv:2605.03975v3, Ref. [55], p. 6

import Mathlib

/-!
# Asymptotically unbiased estimators, Ref. [55]

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3, Ref. [55],
p. 6 (PDF 6): "An asymptotically unbiased estimator is an estimator satisfying
`∀θ ∈ Θ, lim_{n→∞} E[θ̂(n)] = θ`."

`mean n θ` is the expectation `E_θ[θ̂(n)]` of the `n`-copy estimator when the true value is `θ`.
-/

namespace PurifMetrology

open Filter Topology

/-- `∀ θ ∈ Θ, lim_{n → ∞} E_θ[θ̂(n)] = θ`. -/
def AsymptoticallyUnbiased {m : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin m)))
    (mean : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ θ ∈ Θ, Tendsto (fun n => mean n θ) atTop (𝓝 θ)

end PurifMetrology



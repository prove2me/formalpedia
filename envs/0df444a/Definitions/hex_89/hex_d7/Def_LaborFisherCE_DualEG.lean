-- Prove2me | Definitions.hex_89.hex_d7.Def_LaborFisherCE_DualEG
-- name    : LaborFisherCE_DualEG
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:43:57.547485+00:00
-- url     : https://prove2.me/theorems/89d74dcc-6268-53ab-8be8-593120f572e8
-- title:
--   (Dual EG) and its KKT conditions (conditions 1–5 of the proof of Lemma 1)
-- statement:
--   **(Dual EG)** maximizes $\sum_iB_i\log\beta_i-\sum_jE_j\log\alpha_j$ over $p,\beta,\alpha\ge0$ subject to $v_{i\ell}\beta_i\le p_\ell$ and $p_\ell\le c_{j\ell}\alpha_j$. A **KKT point** is $(p,\beta,\alpha)$ with multipliers $\gamma_{i\ell}$ (first family) and $\lambda_{j\ell}$ (second family) such that
--   1. $-B_i/\beta_i+\sum_\ell v_{i\ell}\gamma_{i\ell}\ge0$, $\beta_i>0$, $\beta_i(-B_i/\beta_i+\sum_\ell v_{i\ell}\gamma_{i\ell})=0$;
--   2. $-E_j/\alpha_j+\sum_\ell c_{j\ell}\lambda_{j\ell}\ge0$, $\alpha_j>0$, $\alpha_j(-E_j/\alpha_j+\sum_\ell c_{j\ell}\lambda_{j\ell})=0$;
--   3. $-\sum_i\gamma_{i\ell}+\sum_j\lambda_{j\ell}\ge0$, $p_\ell\ge0$, $p_\ell(-\sum_i\gamma_{i\ell}+\sum_j\lambda_{j\ell})=0$;
--   4. $v_{i\ell}\beta_i\le p_\ell$, $\gamma_{i\ell}\ge0$, $\gamma_{i\ell}(v_{i\ell}\beta_i-p_\ell)=0$;
--   5. $p_\ell\le c_{j\ell}\alpha_j$, $\lambda_{j\ell}\ge0$, $\lambda_{j\ell}(p_\ell-c_{j\ell}\alpha_j)=0$.
--
--   `IsMinRatio p β` says $\beta_i=\min_{\ell\in L(i)}p_\ell/v_{i\ell}$ for every user; `IsMaxRatio p α` says $\alpha_j=\max_\ell p_\ell/c_{j\ell}$ for every worker.
--
--   **Formalization Note** The conditions are transcribed verbatim from p. 29 (the printed $d_{j\ell}$ is the unit disutility $c_{j\ell}$); no constraint qualification enters. The minimum defining $\beta^*$ is over $L(i)$ because the printed $\min_{\ell\in[k]}p_\ell/v_{i\ell}$ divides by $0$ when $v_{i\ell}=0$.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, p. 11, (Dual EG); pp. 29–30, proof of Lemma 1

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# (Dual EG) and its KKT points

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Section 3 (p. 11) and the proof of
Lemma 1 (Appendix C.2, pp. 29–30).

(Dual EG): maximize `Σ_i B_i log β_i − Σ_j E_j log α_j` over `p, β, α ≥ 0` subject to
`v_iℓ β_i ≤ p_ℓ` and `p_ℓ ≤ c_jℓ α_j` (the printed `d_jl` is the unit disutility `c_jℓ`).

A KKT point is `(p̄, β̄, ᾱ)` with multipliers `γ̄` (first constraint family) and `λ̄` (second)
satisfying conditions 1–5 printed on p. 29, transcribed here verbatim as a predicate
(`d_jℓ` read as `c_jℓ`); no constraint qualification is involved. The implicit open domain of the
logarithms appears as `β̄_i > 0`, `ᾱ_j > 0` in conditions 1–2, as printed.

`IsMinRatio` / `IsMaxRatio` describe the multipliers built from a competitive equilibrium in the
converse direction (p. 30): `β*_i = min_{ℓ ∈ L(i)} p*_ℓ / v_iℓ` (the minimum over `L(i)`, where
`v_iℓ > 0`; the printed `min_{ℓ∈[k]}` divides by `v_iℓ = 0` otherwise) and
`α*_j = max_ℓ p*_ℓ / c_jℓ` (printed `d_iℓ`).
-/

namespace LaborFisherCE

open Finset

/-- The KKT conditions 1–5 of (Dual EG) (proof of Lemma 1, p. 29) at `(p, β, α)` with
multipliers `γ` (for `v_iℓ β_i ≤ p_ℓ`) and `lam` (for `p_ℓ ≤ c_jℓ α_j`). -/
def LinearMarket.DualEGKKT {n m k : ℕ} (M : LinearMarket n m k) (p : Fin k → ℝ)
    (β : Fin n → ℝ) (α : Fin m → ℝ) (γ : Fin n → Fin k → ℝ) (lam : Fin m → Fin k → ℝ) :
    Prop :=
  -- 1. stationarity in β
  (∀ i, 0 ≤ -M.B i / β i + ∑ ℓ, M.v i ℓ * γ i ℓ ∧ 0 < β i ∧
      β i * (-M.B i / β i + ∑ ℓ, M.v i ℓ * γ i ℓ) = 0) ∧
  -- 2. stationarity in α
  (∀ j, 0 ≤ -M.E j / α j + ∑ ℓ, M.c j ℓ * lam j ℓ ∧ 0 < α j ∧
      α j * (-M.E j / α j + ∑ ℓ, M.c j ℓ * lam j ℓ) = 0) ∧
  -- 3. stationarity in p
  (∀ ℓ, 0 ≤ -(∑ i, γ i ℓ) + ∑ j, lam j ℓ ∧ 0 ≤ p ℓ ∧
      p ℓ * (-(∑ i, γ i ℓ) + ∑ j, lam j ℓ) = 0) ∧
  -- 4. first constraint family, its multiplier and complementary slackness
  (∀ i ℓ, M.v i ℓ * β i ≤ p ℓ ∧ 0 ≤ γ i ℓ ∧ γ i ℓ * (M.v i ℓ * β i - p ℓ) = 0) ∧
  -- 5. second constraint family, its multiplier and complementary slackness
  (∀ j ℓ, p ℓ ≤ M.c j ℓ * α j ∧ 0 ≤ lam j ℓ ∧ lam j ℓ * (p ℓ - M.c j ℓ * α j) = 0)

/-- `β i = min_{ℓ ∈ L(i)} p ℓ / v i ℓ` for every user `i`: the value is attained at some
`ℓ` with `v_iℓ > 0` and is at most every such ratio. -/
def LinearMarket.IsMinRatio {n m k : ℕ} (M : LinearMarket n m k) (p : Fin k → ℝ)
    (β : Fin n → ℝ) : Prop :=
  ∀ i, (∃ ℓ, 0 < M.v i ℓ ∧ β i = p ℓ / M.v i ℓ) ∧ ∀ ℓ, 0 < M.v i ℓ → β i ≤ p ℓ / M.v i ℓ

/-- `α j = max_ℓ p ℓ / c j ℓ` for every worker `j`: attained and an upper bound. -/
def LinearMarket.IsMaxRatio {n m k : ℕ} (M : LinearMarket n m k) (p : Fin k → ℝ)
    (α : Fin m → ℝ) : Prop :=
  ∀ j, (∃ ℓ, α j = p ℓ / M.c j ℓ) ∧ ∀ ℓ, p ℓ / M.c j ℓ ≤ α j

end LaborFisherCE



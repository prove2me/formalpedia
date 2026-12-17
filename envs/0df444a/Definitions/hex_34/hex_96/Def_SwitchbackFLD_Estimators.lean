-- Prove2me | Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
-- name    : SwitchbackFLD_Estimators
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:58:53.043783+00:00
-- url     : https://prove2.me/theorems/3496f808-5a6b-5f05-b9c6-bd7a3df92a1e
-- title:
--   Two- and three-price designs, the estimators (15)–(22) and asymptotic unbiasedness (Definition 1)
-- statement:
--   1. **Designs.** The two-price design (p. 16) has $S=(p^*,p^*-\epsilon)$ and $q=(1-q,q)$. The three-price design (p. 18) has $S=(p^*,p^*-\epsilon,p^*-2\epsilon)$ and $q=(q_0,q_1,q_2)$.
--   2. **Aggregates.** $C^{(i)}=\frac1{q_iT}\sum_{t\le T}C_t1[p_t=p(i)]$ (15) and $N^{(i)}=\frac1{Tq_i}\sum_{t\le T}N_t1[p_t=p(i)]$ (17).
--   3. **Estimators.**
--      - Naive: $\hat d=(C^{(0)}-C^{(1)})/\epsilon$ (16) and $\hat d=(N^{(0)}-N^{(1)})/\epsilon$ (18).
--      - Three-price: $\hat d=\frac1\epsilon[(N^{(1)}-N^{(2)})-\frac{q_2}{q_1}((N^{(0)}-N^{(1)})-(N^{(1)}-N^{(2)}))]$ (19).
--      - Reconstructions (20): $\hat N^{(0)}=\frac1{Tq_0}\sum_tC_t1[p_t=p(0)]$, $\hat N^{(1)}=\frac1T\sum_tC_t1[p_t=p(0)]+\frac{q_1+q_2}{Tq_1}\sum_tC_t1[p_t=p(1)]$, $\hat N^{(2)}=\frac1T\sum_tC_t$.
--      - Plug-in (21)–(22): (19) with $\hat N^{(i)}$ in place of $N^{(i)}$.
--   4. **Definition 1 (p. 15).** An estimator is asymptotically unbiased over a class of processes (with fixed $q$) if for every $\eta>0$ there is $\epsilon_1>0$ such that for every $\epsilon<\epsilon_1$ and every process in the class, $\mathbb E_\delta[\hat d]$ exists for small $\delta$, $\lim_{\delta\to0^+}\mathbb E_\delta[\hat d]$ exists, and $|\lim_{\delta\to0}\mathbb E[\hat d]-d(p^*)|<\eta$.
--   5. **The class (§3.3):** the model with value bound $V$, Assumptions 1–4 with common constants $\Gamma,d_0,\rho,\epsilon_0,H$ (the measures $\nu$ may vary within the class), Assumption 5, and footnote 5 for every design of the family.
--
--   **Formalization Note** Designs are parametrized by the adjacent gap $\epsilon$. Definition 1's perturbation bound is $\bar\epsilon=\epsilon$ for two prices and $2\epsilon$ for three, which only rescales $\epsilon_1$. $1[p_t=p(i)]$ is equality of price indices, since the design prices are distinct.
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Definition 1 p. 15, (15)–(18) pp. 16–17, (19)–(22) pp. 19–20

import Mathlib
import Definitions.hex_ea.hex_0f.Def_SwitchbackFLD_Assumptions

namespace SwitchbackFLD

/-!
# Two- and three-price designs, the estimators (15)–(22), asymptotic unbiasedness

Wu, Johari, Syrgkanis and Weintraub, *Switchback Price Experiments with Forward-Looking Demand*,
arXiv:2410.14904v2, §3.3 and Definition 1 (p. 15), §5 (two-price design, (15)–(18), pp. 16–17),
§6 (three-price design, (19), p. 19; (20), p. 19; (21)–(22), p. 20).

**Formalization Note.**
* Two-price design (p. 16): `S = (p*, p* − ϵ)`, `q = (1 − q, q)`. Three-price design (p. 18):
  `S = (p*, p* − ϵ, p* − 2ϵ)`, `q = (q0, q1, q2)` with `q0 = 1 − q1 − q2`; here `ϵ` is the
  adjacent price gap.
* `agg q x ι T i = (1/(q_i T)) Σ_{t=1}^T x_t 1[p_t = p(i)]` ((15), (17)); since the design
  prices are distinct for `ϵ > 0`, `1[p_t = p(i)]` is `1[ι(t−1) = i]`. The normalisation uses
  the random `T`.
* An estimator's realisation `est P ϵ δ T ι` is its value on the data the population `P`
  generates under the design with gap `ϵ` and ending probability `δ`, on the horizon `T` and
  price path `ι`. A general estimator (§3.3) is any function of `(T, p_1..p_T, C_1..C_T,
  N_1..N_T)` that may also depend on the design (`ϵ`, `δ`; `p*` and `q` are fixed).
* Definition 1 (p. 15) is uniform over a class: `∀ η > 0, ∃ ϵ1 > 0, ∀ ϵ < ϵ1, ∀` process in the
  class, `lim_{δ→0} E[d̂]` exists and is within `η` of `d(p*)`. The limit is one-sided
  (`δ ↓ 0`, `δ ∈ (0,1)`), and `E[d̂]` exists (the estimator is integrable) for all small `δ`.
  The paper's `ϵ` is the price perturbation bound `ϵ̄ = p* − p(K)` (13); here the design is
  parametrised by its gap `ϵ` (`ϵ̄ = ϵ` for two prices, `2ϵ` for three), which only rescales
  `ϵ1`.
* `InClass` is the class of §3.3 for a design family: the model with value bound `V` and
  Assumptions 1–4 with the common constants `Γ, d0, ρ, ϵ0, H` (reference measures `ν` vary
  inside the class), Assumption 5 (built into the buyers' decisions), and footnote 5 for every
  design of the family.
-/

open MeasureTheory ProbabilityTheory Filter Topology

/-- The two-price design's prices `(p*, p* − ϵ)` (p. 16). -/
def twoS (pstar ϵ : ℝ) : Fin 2 → ℝ := ![pstar, pstar - ϵ]

/-- The two-price design's probabilities `(1 − q, q)` (p. 16). -/
def twoQ (q : ℝ) : Fin 2 → ℝ := ![1 - q, q]

/-- The three-price design's prices `(p*, p* − ϵ, p* − 2ϵ)` (p. 18). -/
def threeS (pstar ϵ : ℝ) : Fin 3 → ℝ := ![pstar, pstar - ϵ, pstar - 2 * ϵ]

/-- Price-normalised aggregate `(1/(q_i T)) Σ_{t=1}^T x_t 1[p_t = p(i)]` ((15), (17)). -/
noncomputable def agg {K : ℕ} (q : Fin (K + 1) → ℝ) (x : ℕ → ℝ) (ι : ℕ → Fin (K + 1)) (T : ℕ)
    (i : Fin (K + 1)) : ℝ :=
  1 / (q i * T) * ∑ t ∈ Finset.Icc 1 T, x t * (if ι (t - 1) = i then 1 else 0)

/-- `C^(i)` (15): price-normalised total sales at price level `i`. -/
noncomputable def Cagg {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population) (T : ℕ)
    (ι : ℕ → Fin (K + 1)) (i : Fin (K + 1)) : ℝ :=
  agg q (totalSales S q δ P ι) ι T i

/-- `N^(i)` (17): price-normalised same-day sales at price level `i`. -/
noncomputable def Nagg {K : ℕ} (S q : Fin (K + 1) → ℝ) (δ : ℝ) (P : Population) (T : ℕ)
    (ι : ℕ → Fin (K + 1)) (i : Fin (K + 1)) : ℝ :=
  agg q (sameDaySales S q δ P ι) ι T i

/-- The naive total-sales estimator (16): `(C^(0) − C^(1))/ϵ`, two-price design. -/
noncomputable def naiveTotal (pstar q : ℝ) (P : Population) (ϵ δ : ℝ) (T : ℕ)
    (ι : ℕ → Fin 2) : ℝ :=
  (Cagg (twoS pstar ϵ) (twoQ q) δ P T ι 0 - Cagg (twoS pstar ϵ) (twoQ q) δ P T ι 1) / ϵ

/-- The naive same-day estimator (18): `(N^(0) − N^(1))/ϵ`, two-price design. -/
noncomputable def naiveSameDay (pstar q : ℝ) (P : Population) (ϵ δ : ℝ) (T : ℕ)
    (ι : ℕ → Fin 2) : ℝ :=
  (Nagg (twoS pstar ϵ) (twoQ q) δ P T ι 0 - Nagg (twoS pstar ϵ) (twoQ q) δ P T ι 1) / ϵ

/-- The three-price combination of (19) applied to aggregates `n0, n1, n2`:
`(1/ϵ)[(n1 − n2) − (q2/q1)((n0 − n1) − (n1 − n2))]`. -/
noncomputable def threeCombo (q : Fin 3 → ℝ) (ϵ n0 n1 n2 : ℝ) : ℝ :=
  1 / ϵ * ((n1 - n2) - q 2 / q 1 * ((n0 - n1) - (n1 - n2)))

/-- The same-day three-price estimator (19). -/
noncomputable def estSameDay3 (pstar : ℝ) (q : Fin 3 → ℝ) (P : Population) (ϵ δ : ℝ) (T : ℕ)
    (ι : ℕ → Fin 3) : ℝ :=
  threeCombo q ϵ (Nagg (threeS pstar ϵ) q δ P T ι 0) (Nagg (threeS pstar ϵ) q δ P T ι 1)
    (Nagg (threeS pstar ϵ) q δ P T ι 2)

/-- The total-sales reconstructions (20) of the same-day aggregates:
`N̂^(0) = (1/(Tq0)) Σ_t C_t 1[p_t = p(0)]`,
`N̂^(1) = (1/T) Σ_t C_t 1[p_t = p(0)] + ((q1 + q2)/(T q1)) Σ_t C_t 1[p_t = p(1)]`,
`N̂^(2) = (1/T) Σ_t C_t`. -/
noncomputable def Nhat (pstar : ℝ) (q : Fin 3 → ℝ) (P : Population) (ϵ δ : ℝ) (T : ℕ)
    (ι : ℕ → Fin 3) : Fin 3 → ℝ :=
  let C := totalSales (threeS pstar ϵ) q δ P ι
  let s : Fin 3 → ℝ := fun i => ∑ t ∈ Finset.Icc 1 T, C t * (if ι (t - 1) = i then 1 else 0)
  ![1 / (T * q 0) * s 0,
    1 / (T : ℝ) * s 0 + (q 1 + q 2) / (T * q 1) * s 1,
    1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, C t]

/-- The total-sales plug-in estimator (21)–(22): (19) with `N̂^(i)` in place of `N^(i)`. -/
noncomputable def estTotal3 (pstar : ℝ) (q : Fin 3 → ℝ) (P : Population) (ϵ δ : ℝ) (T : ℕ)
    (ι : ℕ → Fin 3) : ℝ :=
  threeCombo q ϵ (Nhat pstar q P ϵ δ T ι 0) (Nhat pstar q P ϵ δ T ι 1) (Nhat pstar q P ϵ δ T ι 2)

/-- Definition 1 (Asymptotically unbiased estimator, p. 15), relative to a class `cls` of
processes and fixed probabilities `q`: `est P ϵ δ` is the realised estimator on the data of `P`
under the design with gap `ϵ` and ending probability `δ`. For every `η > 0` there is `ϵ1 > 0`
such that for every `ϵ ∈ (0, ϵ1)` and every process in the class, `E_δ[d̂]` exists for small
`δ`, `lim_{δ→0+} E_δ[d̂]` exists, and it is within `η` of `d(p*)`. -/
def AsympUnbiased {K : ℕ} (q : Fin (K + 1) → ℝ) (cls : Population → Prop)
    (est : Population → ℝ → ℝ → ℕ → (ℕ → Fin (K + 1)) → ℝ) (target : Population → ℝ) :
    Prop :=
  ∀ η > (0 : ℝ), ∃ ϵ1 > (0 : ℝ), ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ1 → ∀ P, cls P →
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), SwIntegrable q δ (est P ϵ δ)) ∧
    ∃ L : ℝ, Tendsto (fun δ => swExp q δ (est P ϵ δ)) (𝓝[>] 0) (𝓝 L) ∧
      |L - target P| < η

/-- The class of §3.3 for the design family `Sfam ϵ` (gap `ϵ`) with probabilities `q`: the
model with value bound `V`, Assumptions 1–4 with common constants `Γ, d0, ρ, ϵ0, H` at the
original price `p*`, and footnote 5 for every valid design of the family (`ϵ > 0` with
nonnegative prices, `δ ∈ (0,1)`).
Assumption 5 is built into the buyers' optimal decisions. -/
def InClass {K : ℕ} (Sfam : ℝ → Fin (K + 1) → ℝ) (q : Fin (K + 1) → ℝ)
    (V Γ d0 ρ ϵ0 H pstar : ℝ) (P : Population) : Prop :=
  IsModel V P ∧ Assumption1 Γ P ∧ Assumption2 P ∧ Assumption3 pstar ϵ0 d0 ρ P ∧
    Assumption4 pstar Γ H d0 ρ ϵ0 P ∧
    ∀ ϵ δ : ℝ, 0 < ϵ → (∀ i, 0 ≤ Sfam ϵ i) → 0 < δ → δ < 1 →
      SalesMeasurable (Sfam ϵ) q δ P

end SwitchbackFLD



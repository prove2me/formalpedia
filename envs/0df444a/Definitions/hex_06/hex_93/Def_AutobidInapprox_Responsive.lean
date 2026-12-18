-- Prove2me | Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
-- name    : AutobidInapprox_Responsive
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:03.533692+00:00
-- url     : https://prove2.me/theorems/069301ed-18e2-5f06-bfaa-8f87887bbd13
-- title:
--   Pacing domination, safe multipliers and responsive learning sequences (Definitions 4.6-4.7)
-- statement:
--   $[1,m_i]$ is **pacing dominated** for $i$ if some $m'_i\in(m_i,M]$ has: for all multipliers $m_{-i}\in[1,M]^{N\setminus\{i\}}$ and items $j$, if $i$ has a highest bid on $j$ under $m'_i$ then $i$ has the strictly highest bid on $j$ under multiplier $1$ (an item obtained through $m'_i$ under any tie rule is obtained through $1$ under that rule). $m_{\mathrm{safe},i}=(1-\mu)\sup\{m_i\ge1:[1,m_i]\text{ pacing dominated}\}$, with $\sup\emptyset=0$ (then Items 2-3 below are void for $i$). The cumulative ratio $r^{(t)}_i=\frac{\sum_{\tau\le t}\sum_jx^{(\tau)}_{ij}v_{ij}}{\sum_{\tau\le t}\sum_jx^{(\tau)}_{ij}p^{(\tau)}_{ij}}\in[0,\infty]$, with $v/0=\infty$ for $v>0$ and $0/0=0$.
--
--   An **$(\alpha,\beta,\mu)$-approximate responsive learning sequence** is (1) a sequence as in Definition 4.1 with slack $\beta$, with (2) $m^{(t)}_i\ge m_{\mathrm{safe},i}$ for all $i,t$, and (3) a constant $c>0$ such that for every $s>0$, autobidder $i$ and $t_1,t_2\in[T]$ with $t_2-t_1>\alpha T$ and $r^{(\tau)}_i\ge1+s$ for all $\tau\in[t_1,t_2-1]$: $\frac1{t_2-t_1}\sum_{\tau=t_1+1}^{t_2}m^{(\tau)}_i\ge\min\{M,(1+cs)m_{\mathrm{safe},i}\}$.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Definitions 4.6-4.7, pp. 20-21 (PDF 22-23)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical ENNReal

namespace AutobidInapprox

namespace Instance

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- **Pacing domination** (Definition 4.6, arXiv:2602.09110v1, p. 20). The interval `[1, m_i]` is
pacing dominated for autobidder `i` if there is a multiplier `m'_i ∈ (m_i, M]` such that, for all
multipliers `m_{-i} ∈ [1, M]^{N∖{i}}` of the other autobidders and every way of resolving ties, an
item obtained by `i` through `m'_i` is also obtained through `1`. Since ties can be resolved
arbitrarily, this says: whenever `i` has a highest bid on item `j` under `m'_i`, it has the strictly
highest bid on `j` under the multiplier `1`. -/
def PacingDominated (i : N) (mi : ℝ) : Prop :=
  ∃ m', mi < m' ∧ m' ≤ I.M ∧
    ∀ mo : N → ℝ, (∀ i', i' ≠ i → 1 ≤ mo i' ∧ mo i' ≤ I.M) → ∀ j,
      (∀ i', i' ≠ i → mo i' * I.val i' j ≤ m' * I.val i j) →
      ∀ i', i' ≠ i → mo i' * I.val i' j < I.val i j

/-- The safe multiplier `m_{safe,i} = (1 − μ) sup m_i` over all pacing dominated intervals
`[1, m_i]` (Definition 4.7, Item 2, p. 21). The set is bounded above by `M`; when no interval is
pacing dominated the supremum is `0`, so `m_{safe,i} = 0` and Items 2 and 3 of Definition 4.7 impose
nothing on `i` (as with `sup ∅ = −∞`). -/
def msafe (μ : ℝ) (i : N) : ℝ := (1 - μ) * sSup {mi | 1 ≤ mi ∧ I.PacingDominated i mi}

/-- Cumulative value `Σ_{τ ≤ t} Σ_j x^{(τ)}_{ij} v_{ij}` of autobidder `i` after `t` rounds. -/
def cumValue (x : ℕ → N → S → ℝ) (i : N) (t : ℕ) : ℝ :=
  ∑ τ ∈ Finset.Icc 1 t, ∑ j, x τ i j * I.val i j

/-- Cumulative payment `Σ_{τ ≤ t} Σ_j x^{(τ)}_{ij} p^{(τ)}_j` of autobidder `i` after `t` rounds. -/
def cumPayment (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (t : ℕ) : ℝ :=
  ∑ τ ∈ Finset.Icc 1 t, ∑ j, x τ i j * I.highestOther (m τ) i j

/-- The cumulative value-to-payment ratio `r^{(t)}_i` (p. 21), in `[0, ∞]`: a positive value over a
zero payment is `∞`, and `0/0 = 0`. -/
def ratio (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (t : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (I.cumValue x i t) / ENNReal.ofReal (I.cumPayment m x i t)

/-- **`(α, β, μ)`-approximate responsive learning sequence** (Definition 4.7, p. 21):
1. a second-price sequence satisfying the `β`-approximate time-average RoS constraints
   (Definition 4.1);
2. `m^{(t)}_i ≥ m_{safe,i}` for every autobidder `i` and round `t ∈ [T]`;
3. there is a constant `c > 0` such that for every `s > 0`, every autobidder `i` and all rounds
   `t₁, t₂ ∈ [T]` with `t₂ − t₁ > αT` and `r^{(τ)}_i ≥ 1 + s` for all `τ ∈ [t₁, t₂ − 1]`,
   `(1/(t₂ − t₁)) Σ_{τ = t₁+1}^{t₂} m^{(τ)}_i ≥ min{M, (1 + cs) m_{safe,i}}`. -/
def IsResponsive (T : ℕ) (α β μ : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) : Prop :=
  I.IsSecondPriceSeq T β m x ∧
  (∀ i, ∀ t ∈ Finset.Icc 1 T, I.msafe μ i ≤ m t i) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
    α * (T : ℝ) < (t₂ : ℝ) - t₁ →
    (∀ τ ∈ Finset.Icc t₁ (t₂ - 1), ENNReal.ofReal (1 + s) ≤ I.ratio m x i τ) →
    min I.M ((1 + c * s) * I.msafe μ i) ≤
      (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i

end Instance

end AutobidInapprox



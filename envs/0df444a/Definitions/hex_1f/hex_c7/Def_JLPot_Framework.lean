-- Prove2me | Definitions.hex_1f.hex_c7.Def_JLPot_Framework
-- name    : JLPot_Framework
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:36:25.184678+00:00
-- url     : https://prove2.me/theorems/1fc7c2b2-02da-5f33-a640-c0769fe2fc78
-- title:
--   Value–bid framework for first-price auction equilibria (Jin–Lu bound)
-- statement:
--   Framework for a self-contained proof of the Jin–Lu efficiency bound for first-price auctions with independent private values (Jin and Lu, arXiv:2207.01761, main theorem: the price of anarchy of the first-price auction is $1-1/e^2$).
--
--   There are $n+1$ bidders. Bidder $j$ draws a (value, bid) pair $(v_j,b_j)$ from a probability measure $\mu_j$ on $\mathbb R^2$, independently across bidders. We write
--
--   1. $B_j(t)=\mu_j(b_j\le t)$ for the bid CDF of bidder $j$ (`bidCDF`), and $B_j^-(t)=\mu_j(b_j<t)$ (`bidCDFlt`);
--   2. $G_j(t)=\prod_{k\ne j}B_k(t)$ for the competing CDF of bidder $j$ (`compCDF`), and $G_j^-(t)=\prod_{k\ne j}B_k^-(t)$ (`compCDFlt`);
--   3. $F(t)=\prod_k B_k(t)$ for the CDF of the highest bid (`topCDF`), and $\hat\gamma=\max\{0,\inf\{t: F(t)>0\}\}$ (`lowBid`);
--   4. $\max_j v_j$ and $\max_j b_j$ for a profile (`maxVal`, `maxBid`).
--
--   A tie rule is a map $\mathrm{sel}:\mathbb R^{n+1}\to\mathbb R^{n+1}$ of selection probabilities. The interim winning probability of bidder $j$ at a pure bid $a$ is
--
--   $$W_j(a)=\mathbf 1[a\ge 0]\int \mathrm{sel}(b_{-j},a)_j\,\prod_{k}d\mu_k^{\mathrm{bid}}(b_k)$$
--
--   (`winProb`; negative bids never win), and the realized welfare of a profile is $\sum_j \mathbf 1[b_j\ge 0]\,v_j\,\mathrm{sel}(b)_j$ (`welfare`).
--
--   `FPEq μ sel V` says that the tie rule is measurable, nonnegative, sums to one and only selects highest bidders, and that almost every (value, bid) pair $(v,b)$ of bidder $j$ satisfies $0\le v\le V$, $b\le v$ and the best-response condition
--
--   $$(v-a)\,W_j(a)\le (v-b)\,W_j(b)\qquad\text{for all } a\in\mathbb R.$$
--
--   `Reg μ g V` is a regularity package above a bottom level $g\ge 0$: $F>0$ on $(g,\infty)$; values in $[0,V]$ with no overbidding; no bid atoms above $g$; bid CDFs Lipschitz on compact subintervals of $(g,\infty)$; values monotone in bids above $g$; the *holder constraint* ($t\mapsto (v-t)G_j(t)$ is nonincreasing on $[\max(b,g),\infty)$ for a.e. type $(v,b)$ of bidder $j$); and the winner's optimality condition $(v-c)G_j(c)\le(v-b)G_j(b)$ for $g<c\le b$.
--
--   **Formalization Note** Values and bids are stored as pairs in $\mathbb R\times\mathbb R$; probabilities are converted to reals with `toReal`.
-- source:
--   Jin, Lu: The Price of Anarchy of First Price Auctions, arXiv:2207.01761, Section 2 (model, Lemmas 2.4-2.13); framework for our potential-function proof of the main theorem

import Mathlib

namespace JLPot

open MeasureTheory

variable {n : ℕ}

/-- CDF of bidder `j`'s bid, where `μ j` is the joint law of (value, bid). -/
noncomputable def bidCDF (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  (μ j {p : ℝ × ℝ | p.2 ≤ t}).toReal

/-- Probability that bidder `j` bids strictly below `t`. -/
noncomputable def bidCDFlt (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  (μ j {p : ℝ × ℝ | p.2 < t}).toReal

/-- Competing CDF: probability that all bidders other than `j` bid at most `t`. -/
noncomputable def compCDF (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, bidCDF μ k t

/-- Probability that all bidders other than `j` bid strictly below `t`. -/
noncomputable def compCDFlt (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, bidCDFlt μ k t

/-- CDF of the highest bid. -/
noncomputable def topCDF (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  ∏ k, bidCDF μ k t

/-- The lowest relevant bid level `max 0 (inf {t | topCDF t > 0})`. -/
noncomputable def lowBid (μ : Fin (n + 1) → Measure (ℝ × ℝ)) : ℝ :=
  max 0 (sInf {t : ℝ | 0 < topCDF μ t})

/-- Highest value in a profile of (value, bid) pairs. -/
noncomputable def maxVal (x : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => (x j).1)

/-- Highest bid in a profile of (value, bid) pairs. -/
noncomputable def maxBid (x : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => (x j).2)

/-- Interim winning probability of bidder `j` at a pure bid `a` (negative bids never win). -/
noncomputable def winProb (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (j : Fin (n + 1)) (a : ℝ) : ℝ :=
  if 0 ≤ a then
    ∫ bs, sel (Function.update bs j a) j ∂(Measure.pi fun k => (μ k).map Prod.snd)
  else 0

/-- Realized welfare: value of the selected bidder, if the selected bid is nonnegative. -/
noncomputable def welfare (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ × ℝ) : ℝ :=
  ∑ j, if 0 ≤ (x j).2 then (x j).1 * sel (fun k => (x k).2) j else 0

/-- A first-price auction equilibrium in value–bid form: independent (value, bid) laws `μ j`,
a measurable randomized tie rule `sel` selecting a highest bidder, values in `[0, V]`,
no overbidding, and almost surely optimal bids against every real deviation. -/
structure FPEq (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) : Prop where
  prob : ∀ j, IsProbabilityMeasure (μ j)
  sel_meas : ∀ j, Measurable fun b => sel b j
  sel_nonneg : ∀ b j, 0 ≤ sel b j
  sel_sum : ∀ b, ∑ j, sel b j = 1
  sel_highest : ∀ b j, 0 < sel b j → ∀ k, b k ≤ b j
  good : ∀ j, ∀ᵐ p ∂(μ j), 0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1 ∧
    ∀ a, (p.1 - a) * winProb μ sel j a ≤ (p.1 - p.2) * winProb μ sel j p.2

/-- Regularity package of an equilibrium above the bottom level `g` (used by the potential
argument). -/
structure Reg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) : Prop where
  prob : ∀ j, IsProbabilityMeasure (μ j)
  g_nonneg : 0 ≤ g
  top_pos : ∀ t, g < t → 0 < topCDF μ t
  val : ∀ j, ∀ᵐ p ∂(μ j), 0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1
  noatom : ∀ j t, g < t → μ j {p : ℝ × ℝ | p.2 = t} = 0
  lip : ∀ j a b, g < a → ∃ K : NNReal, LipschitzOnWith K (bidCDF μ j) (Set.Icc a b)
  mono : ∀ j, ∀ᵐ p ∂(μ j), ∀ᵐ q ∂(μ j), g < p.2 → q.2 < p.2 → q.1 ≤ p.1
  hold : ∀ j, ∀ᵐ p ∂(μ j), ∀ t₁ t₂, max p.2 g ≤ t₁ → t₁ ≤ t₂ →
    (p.1 - t₂) * compCDF μ j t₂ ≤ (p.1 - t₁) * compCDF μ j t₁
  win : ∀ j, ∀ᵐ p ∂(μ j), g < p.2 → ∀ c, g < c → c ≤ p.2 →
    (p.1 - c) * compCDF μ j c ≤ (p.1 - p.2) * compCDF μ j p.2

end JLPot



-- Prove2me | Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws
-- name    : IdentityTesting39_ExactRadius_HeadLaws
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T16:50:30.912949+00:00
-- url     : https://prove2.me/theorems/fc0fe153-6417-49eb-8c76-62c6b568d5b7
-- title:
--   Two-point laws and the prepared/augmented tail families of §6
-- statement:
--   Two-point scalar laws and the interfaces of the large-atom lower bound (§§6.1–6.3).
--
--   For real numbers $\ell\le u$ and $p\in[0,1]$, the **two-point law** $\mathrm{TP}(\ell,u,p)$ takes the value $u$ with probability $p$ and $\ell$ with probability $1-p$. Relative to a reference mass $q$ it has mean $m=\ell+p(u-\ell)$, variance $p(1-p)(u-\ell)^2$, expected excess $\mathbb E(U-q)_+=(1-p)(\ell-q)_++p(u-q)_+$, excess variance $p(1-p)\bigl((u-q)_+-(\ell-q)_+\bigr)^2$ and expected squared displacement $\mathbb E(U-q)^2=(1-p)(\ell-q)^2+p(u-q)^2$.
--
--   A **prepared** tail coordinate (§6.1) is a nonnegative two-point law with mean at least $q$ that is either deterministic, *local* ($0<q$, support $q\pm s$ with $s\le q$, upper probability at least $1/2$), or *sparse* ($0<q$, support $\{0,u\}$ with $u\ge 2q$). These are the minimum-variance laws of (8) after projecting the tail means up to the reference. A **prepared family** keeps the tail excess constraint $\sum_{i\ne i_0}\mathbb E(U_i-q_i)_+\ge\varepsilon$ and the tail costs $n\sum_{i\ne i_0}T_{q_i}(m_i)\le j$, $n^2\sum_{i\ne i_0}\Phi_{q_i}(\mathbb E(U_i-q_i)^2)\le j$.
--
--   An **augmented family** (§§6.2–6.3) with constant $K$ and local set $A$ records the estimates used for observation closeness: bounded centered support $n\max(u-m,\ell-m)^2\le m$ on $A$; $n^2\sum_{A}v_i^2/m_i^2\le Kj$ and $n^2\sum_{\text{tail}\setminus A}v_i\le K\sqrt j$; a strict excess margin $\sum_i\mathbb E(U_i-q_i)_+>\varepsilon$ with total excess variance at most $1/100$ of the squared margin; tail mean total at most $15/16$; $n\sum v_i\le K\sqrt j$; and $n\sum_i(\sqrt{r_i}-\sqrt{q_i})^2\le K\sqrt j$ with the head mean $r_{i_0}=1-\sum_{\text{tail}}m_i$.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §5 display (8) (printed p.6, local and sparse laws), §6.1–6.3 (printed pp.7–9)

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace IdentityTesting39.ExactRadius

/-- The two-point law taking the value `lo` with probability `1-p` and `hi` with probability `p`. -/
def twoPointLaw (lo hi p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1-p) • Measure.dirac lo + ENNReal.ofReal p • Measure.dirac hi

/-- Mean of the two-point law. -/
def tpMean (lo hi p : ℝ) : ℝ := lo + p*(hi-lo)
/-- Variance of the two-point law. -/
def tpVar (lo hi p : ℝ) : ℝ := p*(1-p)*(hi-lo)^2
/-- Expected excess `E(U-q)_+` of the two-point law. -/
def tpExcess (q lo hi p : ℝ) : ℝ := (1-p)*max (lo-q) 0 + p*max (hi-q) 0
/-- Variance of the excess `(U-q)_+` of the two-point law. -/
def tpExcessVar (q lo hi p : ℝ) : ℝ := p*(1-p)*(max (hi-q) 0 - max (lo-q) 0)^2
/-- Expected squared displacement `E(U-q)^2` of the two-point law. -/
def tpDisp (q lo hi p : ℝ) : ℝ := (1-p)*(lo-q)^2 + p*(hi-q)^2

/-- §6.1: a prepared tail coordinate: a nonnegative two-point law with mean at least `q` which is
deterministic, local (symmetric about `q`, upper probability at least 1/2) or sparse (lower value
zero, upper value at least `2q`). -/
def HeadPrepared (q lo hi p : ℝ) : Prop :=
  0 ≤ lo ∧ lo ≤ hi ∧ 0 ≤ p ∧ p ≤ 1 ∧ q ≤ tpMean lo hi p ∧
  ((p = 1 ∧ lo = hi) ∨
   (0 < q ∧ 1/2 ≤ p ∧ p < 1 ∧ lo < q ∧ lo + hi = 2*q) ∨
   (0 < q ∧ 0 < p ∧ p < 1 ∧ lo = 0 ∧ 2*q ≤ hi))

/-- §6.1: prepared tail laws keeping the tail excess constraint and the tail costs. -/
def HeadPreparedFamily {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι)
    (lo hi p : ι → ℝ) : Prop :=
  (∀ i, i ≠ i₀ → HeadPrepared (q i) (lo i) (hi i) (p i)) ∧
  ε ≤ ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) ∧
  n * ∑ i ∈ Finset.univ.erase i₀, triangularCost (q i) (tpMean (lo i) (hi i) (p i)) ≤ j ∧
  n^2 * ∑ i ∈ Finset.univ.erase i₀, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) ≤ j

/-- §§6.2–6.3: augmented tail laws with a strict excess margin and the estimates used for
observation closeness; `A` is the set of local coordinates controlled through χ². -/
def HeadAugmentedFamily {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n K j : ℝ)
    (i₀ : ι) (lo hi p : ι → ℝ) (A : Finset ι) : Prop :=
  A ⊆ Finset.univ.erase i₀ ∧
  (∀ i, i ≠ i₀ → 0 ≤ lo i ∧ lo i ≤ hi i ∧ 0 ≤ p i ∧ p i ≤ 1) ∧
  (∀ i ∈ A, 0 < tpMean (lo i) (hi i) (p i) ∧
    n * max ((hi i - tpMean (lo i) (hi i) (p i))^2) ((lo i - tpMean (lo i) (hi i) (p i))^2) ≤
      tpMean (lo i) (hi i) (p i)) ∧
  n^2 * ∑ i ∈ A, (tpVar (lo i) (hi i) (p i))^2 / (tpMean (lo i) (hi i) (p i))^2 ≤ K*j ∧
  n^2 * ∑ i ∈ (Finset.univ.erase i₀) \ A, tpVar (lo i) (hi i) (p i) ≤ K*Real.sqrt j ∧
  ε < ∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) ∧
  ∑ i ∈ Finset.univ.erase i₀, tpExcessVar (q i) (lo i) (hi i) (p i) ≤
    (1/100) * (∑ i ∈ Finset.univ.erase i₀, tpExcess (q i) (lo i) (hi i) (p i) - ε)^2 ∧
  ∑ i ∈ Finset.univ.erase i₀, tpMean (lo i) (hi i) (p i) ≤ 15/16 ∧
  n * ∑ i ∈ Finset.univ.erase i₀, tpVar (lo i) (hi i) (p i) ≤ K*Real.sqrt j ∧
  n * ∑ i, (Real.sqrt (if i = i₀ then 1 - ∑ k ∈ Finset.univ.erase i₀, tpMean (lo k) (hi k) (p k)
      else tpMean (lo i) (hi i) (p i)) - Real.sqrt (q i))^2 ≤ K*Real.sqrt j

end IdentityTesting39.ExactRadius



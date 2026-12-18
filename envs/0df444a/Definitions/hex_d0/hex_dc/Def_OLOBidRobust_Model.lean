-- Prove2me | Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
-- name    : OLOBidRobust_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:12:14.364379+00:00
-- url     : https://prove2.me/theorems/d0dcee6d-2e0b-5bb9-936f-c309e59aa3b5
-- title:
--   Section 2 and 3.3 — first-price bidding model: u, Rev, Myer, Regret (2), quantiles P, (3), ∇_p u, LRegret (4), Q, (5), (6), ∇_q u, s_q
-- statement:
--   The repeated first-price auction model. There are $K+1$ bids $b_i = i\varepsilon$, $i=0,\dots,K$. A value distribution is a probability measure $\mu$ on $\mathbb R$ with $\mu([0,1])=1$ and CDF $F$; $F^-(y)=\inf\{v\in[0,1]: F(v)\ge y\}$. A bidding strategy $s$ maps a value to (the index of) a bid. Against the highest competing bid $h=b_i$ the buyer's utility is $u(s\mid F,h)=\mathbb E_{v\sim F}[(v-s(v))\mathbf 1(s(v)\ge h)]$ and the seller's revenue $\mathrm{Rev}(s,h)=\mathbb E_{v\sim F}[s(v)\mathbf 1(s(v)\ge h)]$; for $d\in\Delta_{K+1}$, $u(s\mid F,d)=\sum_i d_i u(s\mid F,b_i)$ and $\mathrm{Rev}(s\mid F,d)=\sum_i d_i\mathrm{Rev}(s,b_i)$. $\mathrm{Myer}(F)=\sup_{r\in[0,1]} r(1-F(r))$. With a probability vector over competing-bid sequences $(h_1,\dots,h_T)$, $\mathrm{Regret}(A\mid F)=\sup_s\sum_t\mathbb E[u(s\mid F,h_t)]-\sum_t\mathbb E[u(A_t\mid F,h_t)]$ (2).
--
--   Quantile formulation: $P=\{p\in[0,1]^K: p_j\ge p_{j+1}\}$, $p_0=1$, $p_{K+1}=0$; a strategy's quantiles $p_j=\mathbb P(s(v)\ge b_j)$; $u(p\mid F,d)=\sum_i d_i\big(\int_{1-p_i}^1F^-(u)\,du-\sum_{j\ge i}b_j(p_j-p_{j+1})\big)$ (3); $[\nabla_p u(p\mid F,b_i)]_j$ is $0$ for $j<i$, $F^-(1-p_i)-b_i$ for $j=i$ and $-\varepsilon$ for $j>i$; $\mathrm{LRegret}(A\mid F)=\sup_{p\in P}\sum_t\mathbb E[\langle\nabla u(p_t\mid F,h_t),p-p_t\rangle]$ (4).
--
--   Simplex formulation: $Q=\Delta_{K+1}$, $M_{Q\to P}(q)_i=\sum_{\ell>i}q_\ell$, $M_{P\to Q}(p)_i=p_{i-1}-p_i$; $q_{s,j}=\mathbb P(s(v)=b_{j-1})$; $u(q\mid F,d)=\sum_i d_i\big(\int_{\sum_{\ell\le i}q_\ell}^1F^-(u)\,du-\sum_{j\ge i}b_jq_{j+1}\big)$ (5); $\mathrm{Rev}(q\mid d)=\sum_i d_i\sum_{j\ge i}b_jq_{j+1}$ (6); $[\nabla_q u(q\mid F,b_i)]_j$ is $0$ for $j\le i$ and $F^-(\sum_{\ell\le i}q_\ell)-b_{j-1}$ for $j\ge i+1$ (Lemma 2 item 2, defined by this formula); $s_q$ bids $b_i$ on $(F^-(\sum_{\ell\le i}q_\ell),F^-(\sum_{\ell\le i+1}q_\ell)]$, $b_0$ on $[0,F^-(q_1)]$ and $b_K$ above $F^-(\sum_{\ell\le K}q_\ell)$. $\|F-G\|_\infty=\sup_{x\in[0,1]}|F(x)-G(x)|$.
--
--   **Formalization Note.** Strategies are index-valued ($s:\mathbb R\to\mathrm{Fin}(K+1)$). Lean's $p$ coordinate $k$ is the paper's $p_{k+1}$; Lean's $q$ coordinate $m$ is the paper's $q_{m+1}$ (the probability of $b_m$). Myer is a supremum (equal to the paper's max for continuous $F$). Regret's supremum ranges over measurable strategies. The expectation over $h_t$ is a probability vector on the finite set of sequences.
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Section 2, pp. 5-7 (PDF 7-9); Section 3.1, p. 9 (PDF 11); Section 3.3, pp. 10-11 (PDF 12-13)

import Mathlib

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open Classical

noncomputable section

namespace OLOBidRobust

/-! Repeated first-price auctions with a finite bid grid (Cai, Luo, Wei and Zheng,
*Is Online Linear Optimization Sufficient for Strategic Robustness?*, arXiv:2602.12253v2,
Section 2, pp. 5-7 (PDF 7-9); Section 3.1, p. 9 (PDF 11); Section 3.3, pp. 10-11 (PDF 12-13)).

Conventions.
* `K + 1` bids `b_i = i * ε`, `i : Fin (K + 1)` (`i = 0, …, K`); the paper assumes `0 < ε ≤ 1 / K`.
* A value distribution is a measure `μ` on `ℝ` with `μ (Icc 0 1) = 1`; its CDF is
  `ProbabilityTheory.cdf μ`. Absolute continuity (the paper's footnote 2) is `μ ≪ volume`,
  imposed only where the paper needs it.
* A bidding strategy `s : ℝ → Fin (K + 1)` returns the *index* of the bid `b_{s v}`; only its
  values on `[0, 1]` matter.
* The competing bid `h ∈ {b_0, …, b_K}` is given by its index `h : Fin (K + 1)`; a distribution
  `d ∈ Δ_{K+1}` of `h` is `d : Fin (K + 1) → ℝ` in `stdSimplex`.
* Bidding quantiles `p ∈ P ⊆ [0,1]^K`: Lean coordinate `k : Fin K` is the paper's `p_{k+1}`;
  `pExt p j` is the paper's `p_j` for every `j : ℕ`, with `p_0 = 1` and `p_j = 0` for `j ≥ K + 1`.
* Bidding probabilities `q ∈ Q = Δ_{K+1}`: Lean coordinate `m : Fin (K + 1)` is the paper's
  `q_{m+1}`, the probability of bidding `b_m`; `psum q i = ∑_{ℓ=1}^{i} q_ℓ` (paper indices). -/

/-- The bid `b_i = i * ε` (p. 5). -/
def bid (ε : ℝ) {K : ℕ} (i : Fin (K + 1)) : ℝ := ((i : ℕ) : ℝ) * ε

/-- A bidding strategy `s : [0,1] → {b_0, …, b_K}`, encoded by the index of the bid. -/
abbrev Strategy (K : ℕ) := ℝ → Fin (K + 1)

/-- `s` is a measurable, non-decreasing and left-continuous bidding strategy on `[0, 1]`
(p. 7): non-decreasing on `[0,1]`, and `v ↦ b_{s v}` is left-continuous at every `v ∈ (0, 1]`.
Measurability of `s` on `ℝ` only fixes the irrelevant values outside `[0, 1]`. -/
def IsMonoLC (ε : ℝ) {K : ℕ} (s : Strategy K) : Prop :=
  Measurable s ∧ MonotoneOn s (Icc (0 : ℝ) 1) ∧
    ∀ v ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt (fun w => bid ε (s w)) (Iio v) v

/-- The generalized inverse `F⁻(y) = inf {v ∈ [0, 1] | F(v) ≥ y}` (p. 7). -/
def genInv (F : ℝ → ℝ) (y : ℝ) : ℝ := sInf {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ y ≤ F v}

/-- The buyer's expected utility `u(s | F, h) = E_{v∼F}[(v − s(v)) 1(s(v) ≥ h)]` against the
competing bid `h = b_h` (p. 5). -/
def uSb (μ : Measure ℝ) (ε : ℝ) {K : ℕ} (s : Strategy K) (h : Fin (K + 1)) : ℝ :=
  ∫ v, (if bid ε h ≤ bid ε (s v) then v - bid ε (s v) else 0) ∂μ

/-- `u(s | F, d) = ∑_i d_i u(s | F, b_i)` (p. 7). -/
def uS (μ : Measure ℝ) (ε : ℝ) {K : ℕ} (s : Strategy K) (d : Fin (K + 1) → ℝ) : ℝ :=
  ∑ i, d i * uSb μ ε s i

/-- The seller's revenue `Rev(s, h) = E_{v∼F}[s(v) 1(s(v) ≥ h)]` (p. 6). -/
def RevSb (μ : Measure ℝ) (ε : ℝ) {K : ℕ} (s : Strategy K) (h : Fin (K + 1)) : ℝ :=
  ∫ v, (if bid ε h ≤ bid ε (s v) then bid ε (s v) else 0) ∂μ

/-- `Rev(s | F, d) = ∑_i d_i Rev(s, b_i)` (used in (6) and Lemma 4). -/
def RevS (μ : Measure ℝ) (ε : ℝ) {K : ℕ} (s : Strategy K) (d : Fin (K + 1) → ℝ) : ℝ :=
  ∑ i, d i * RevSb μ ε s i

/-- Myerson's revenue `Myer(F) = sup_{r ∈ [0, 1]} r (1 − F(r))` (p. 6; the paper writes `max`,
which is attained when `F` is continuous). -/
def Myer (F : ℝ → ℝ) : ℝ := sSup ((fun r => r * (1 - F r)) '' Icc (0 : ℝ) 1)

/-- Expectation over the randomness of the competing-bid sequence `(h_1, …, h_T)`: `mu` is a
probability vector on the finite set `{b_0, …, b_K}^T` of sequences (Lean round `t : Fin T` is the
paper's round `t + 1`). -/
def Eseq {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ) (X : (Fin T → Fin (K + 1)) → ℝ) : ℝ :=
  ∑ hs, mu hs * X hs

/-- Regret (2), p. 6: `sup_s ∑_t E[u(s | F, h_t)] − ∑_t E[u(A_t | F, h_t)]`, the supremum over all
(measurable) strategies, outside the expectation. The algorithm's strategy `A t hs` in round `t` may
depend on the realised competing-bid sequence `hs`. -/
def Regret (μ : Measure ℝ) (ε : ℝ) {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ)
    (A : Fin T → (Fin T → Fin (K + 1)) → Strategy K) : ℝ :=
  (⨆ s : {s : Strategy K // Measurable s}, ∑ t, Eseq mu (fun hs => uSb μ ε s.1 (hs t)))
    - ∑ t, Eseq mu (fun hs => uSb μ ε (A t hs) (hs t))

/-- The seller's total expected revenue `∑_t E[Rev(A_t, h_t)]` (p. 6). -/
def totalRev (μ : Measure ℝ) (ε : ℝ) {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ)
    (A : Fin T → (Fin T → Fin (K + 1)) → Strategy K) : ℝ :=
  ∑ t, Eseq mu (fun hs => RevSb μ ε (A t hs) (hs t))

/-! ### The quantile formulation (Section 2.1, p. 7) -/

/-- The space of bidding quantiles `P = {p ∈ [0, 1]^K | p_j ≥ p_{j+1}}`. -/
def PSet (K : ℕ) : Set (Fin K → ℝ) := {p | (∀ j, p j ∈ Icc (0 : ℝ) 1) ∧ Antitone p}

/-- The paper's `p_j` for every `j : ℕ`: `p_0 = 1`, `p_j` for `j ∈ [K]` is the Lean coordinate
`j − 1`, and `p_j = 0` for `j ≥ K + 1`. -/
def pExt {K : ℕ} (p : Fin K → ℝ) (j : ℕ) : ℝ :=
  if h0 : j = 0 then 1 else if h : j ≤ K then p ⟨j - 1, by omega⟩ else 0

/-- The bidding quantiles of a strategy, `p_j = P_{v∼F}(s(v) ≥ b_j)` for `j ∈ [K]`
(Lean coordinate `k` is `j = k + 1`). -/
def pS (μ : Measure ℝ) {K : ℕ} (s : Strategy K) : Fin K → ℝ :=
  fun k => (μ {v | k.val + 1 ≤ (s v).val}).toReal

/-- (3) at a deterministic competing bid `h = b_i`:
`∫_{1−p_i}^1 F⁻(u) du − ∑_{j=i}^K b_j (p_j − p_{j+1})`. -/
def uPb (F : ℝ → ℝ) (ε : ℝ) {K : ℕ} (p : Fin K → ℝ) (i : Fin (K + 1)) : ℝ :=
  (∫ u in (1 - pExt p i.val)..1, genInv F u)
    - ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j),
        bid ε j * (pExt p j.val - pExt p (j.val + 1))

/-- (3): `u(p | F, d) = ∑_i d_i (∫_{1−p_i}^1 F⁻ − ∑_{j ≥ i} b_j (p_j − p_{j+1}))`. -/
def uP (F : ℝ → ℝ) (ε : ℝ) {K : ℕ} (p : Fin K → ℝ) (d : Fin (K + 1) → ℝ) : ℝ :=
  ∑ i, d i * uPb F ε p i

/-- The gradient `∇_p u(p | F, b_i)` of the proof of Theorem 2 (p. 9): coordinate `j ∈ [K]` is
`0` if `j < i`, `F⁻(1 − p_i) − b_i` if `j = i`, `−ε` if `j > i` (Lean coordinate `k` is
`j = k + 1`). -/
def gradP (F : ℝ → ℝ) (ε : ℝ) {K : ℕ} (p : Fin K → ℝ) (i : Fin (K + 1)) : Fin K → ℝ :=
  fun k => if k.val + 1 < i.val then 0
    else if k.val + 1 = i.val then genInv F (1 - pExt p i.val) - bid ε i else -ε

/-- Linearized regret (4), p. 9: `sup_{p ∈ P} ∑_t E[⟨∇u(p_t | F, h_t), p − p_t⟩]`, where `pt t hs`
is the algorithm's bidding quantile vector in round `t` on the competing-bid sequence `hs`. -/
def LRegret (F : ℝ → ℝ) (ε : ℝ) {K T : ℕ} (mu : (Fin T → Fin (K + 1)) → ℝ)
    (pt : Fin T → (Fin T → Fin (K + 1)) → (Fin K → ℝ)) : ℝ :=
  ⨆ p : PSet K, ∑ t, Eseq mu (fun hs =>
    ∑ k, gradP F ε (pt t hs) (hs t) k * (p.1 k - pt t hs k))

/-! ### The simplex formulation (Section 3.3, pp. 10-11) -/

/-- `Q = Δ_{K+1}`; Lean coordinate `m` is the paper's `q_{m+1}`. -/
abbrev QSet (K : ℕ) : Set (Fin (K + 1) → ℝ) := stdSimplex ℝ (Fin (K + 1))

/-- `M_{Q→P}(q)_i = ∑_{ℓ=i+1}^{K+1} q_ℓ`, `i ∈ [K]`, on all of `ℝ^{K+1}` (p. 10). -/
def MQP {K : ℕ} (x : Fin (K + 1) → ℝ) : Fin K → ℝ :=
  fun k => ∑ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => k.val < m.val), x m

/-- `M_{P→Q}(p)_i = p_{i−1} − p_i`, `i ∈ [K + 1]` (p. 10). -/
def MPQ {K : ℕ} (p : Fin K → ℝ) : Fin (K + 1) → ℝ :=
  fun m => pExt p m.val - pExt p (m.val + 1)

/-- The partial sum `∑_{ℓ=1}^{i} q_ℓ` (paper indices), i.e. the Lean coordinates `m < i`. -/
def psum {K : ℕ} (q : Fin (K + 1) → ℝ) (i : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin (K + 1) => m.val < i), q m

/-- The bidding probabilities of a strategy, `q_{s,j} = P_{v∼F}(s(v) = b_{j−1})`
(Lemma 2 item 3; Lean coordinate `m` is the probability of bidding `b_m`). -/
def qS (μ : Measure ℝ) {K : ℕ} (s : Strategy K) : Fin (K + 1) → ℝ :=
  fun m => (μ {v | s v = m}).toReal

/-- (5) at `h = b_i`: `∫_{∑_{ℓ≤i} q_ℓ}^1 F⁻(u) du − ∑_{j=i}^K b_j q_{j+1}`. -/
def uQb (F : ℝ → ℝ) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : ℝ :=
  (∫ u in (psum q i.val)..1, genInv F u)
    - ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q j

/-- (5): `u(q | F, d) = ∑_i d_i (∫_{∑_{ℓ≤i} q_ℓ}^1 F⁻ − ∑_{j ≥ i} b_j q_{j+1})`. -/
def uQ (F : ℝ → ℝ) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) (d : Fin (K + 1) → ℝ) : ℝ :=
  ∑ i, d i * uQb F ε q i

/-- (6) at `h = b_i`: `∑_{j=i}^K b_j q_{j+1}`. -/
def RevQb (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) (i : Fin (K + 1)) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 1) => i ≤ j), bid ε j * q j

/-- (6): `Rev(q | d) = ∑_i d_i ∑_{j ≥ i} b_j q_{j+1}`. -/
def RevQ (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) (d : Fin (K + 1) → ℝ) : ℝ :=
  ∑ i, d i * RevQb ε q i

/-- The vector `∇_q u(q | F, b_i)` printed in Lemma 2 item 2 (p. 11): paper coordinate
`j ∈ [K + 1]` is `0` if `j ≤ i` and `F⁻(∑_{ℓ=1}^{i} q_ℓ) − b_{j−1}` if `j ≥ i + 1`. With Lean
coordinate `m = j − 1`: `0` if `m < i`, else `F⁻(psum q i) − b_m`. It is defined by this formula
(the pullback of `∇_p u` through `M_{Q→P}`), not as a Fréchet derivative. -/
def gradQ (F : ℝ → ℝ) (ε : ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) (i : Fin (K + 1)) :
    Fin (K + 1) → ℝ :=
  fun m => if m.val < i.val then 0 else genInv F (psum q i.val) - bid ε m

/-- The strategy `s_q` (Lemma 2 item 4, p. 11; `s_{q, F̂}` of Algorithm 2, p. 14) built from
bidding probabilities `q` and a CDF `F`: `b_0` on `[0, F⁻(q_1)]`, `b_i` on
`(F⁻(∑_{ℓ≤i} q_ℓ), F⁻(∑_{ℓ≤i+1} q_ℓ)]` for `i ∈ [K]`, and `b_K` on `(F⁻(∑_{ℓ≤K} q_ℓ), 1]`.
Equivalently, `s_q(v)` is the largest index `i` with `F⁻(∑_{ℓ≤i} q_ℓ) < v` (and `0` if none). -/
def sQ (F : ℝ → ℝ) {K : ℕ} (q : Fin (K + 1) → ℝ) : Strategy K := fun v =>
  (Finset.univ.filter (fun i : Fin (K + 1) => genInv F (psum q i.val) < v)).sup id

/-- `‖F − G‖_∞ = sup_{x ∈ [0, 1]} |F(x) − G(x)|`. -/
def supDist (F G : ℝ → ℝ) : ℝ := ⨆ x : Icc (0 : ℝ) 1, |F x - G x|

end OLOBidRobust



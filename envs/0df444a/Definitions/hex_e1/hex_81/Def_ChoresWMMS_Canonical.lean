-- Prove2me | Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical
-- name    : ChoresWMMS_Canonical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:51.336552+00:00
-- url     : https://prove2.me/theorems/e181f315-23ed-5614-81c2-bca259b6d118
-- title:
--   Canonical instances (Definition 2) and the reduction steps I → I₁ → I₂ → I₃ → I₄
-- statement:
--   Definition 2 as printed: an instance on agents $a_1,\dots,a_n$ and items $e_1,\dots,e_m$ is canonical if it is valid, $w_1\ge\dots\ge w_n$, $\sum w_i=1$, every $w_i=w_1/2^p$ ($p\in\mathbb N$), every $v_i(M)=1$, every item cost is $w_1/2^p$ ($p\in\mathbb N$, so no cost is zero), $v_i(e_1)\ge\dots\ge v_i(e_m)$ for every agent, and $\mathrm{WMMS}_i=w_i$. The reduction steps of Appendix A.1, with $w_1$ the largest weight: $I_1$ rounds every weight up to $w_1/2^p$, $p=\lfloor\log_{1/2}(w_i/w_1)\rfloor$; $I_2$ adds, for WMMS-defining partitions $B^i$, items $e^i_j$ worth $\mathrm{WMMS}_i/w_i\cdot w_j-v_i(B^i_j)$ to agent $i$ and $0$ to others; $I_3$ divides the weights by $\sum_l w_l$ and agent $i$'s costs by $v_i(M)$; $I_4$ rounds every positive cost down to $w_1/2^q$, $q=\lceil\log_{1/2}(v_i(e)/w_1)\rceil$ (a zero cost stays zero), and adds compensating items $e^{i,j}_t$ worth $w_1/2^{q_t}$ to agent $i$ and $0$ to others, where the positive integers $q_t$ satisfy $v_i(B^i_j)-v'_i(B^i_j)=\sum_t w_1/2^{q_t}$.
-- source:
--   Bo Li, Fangxiao Wang and Shiji Xing, Constant Weighted Maximin Share Approximations for Chores, arXiv:2510.06581v2, Definition 2, pp. 7-8; Appendix A.1, pp. 26-28

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

/-!
# Canonical instances (Definition 2) and the reduction steps `I → I₁ → I₂ → I₃ → I₄`

arXiv:2510.06581v2, Definition 2 (pp. 7–8) and Appendix A.1 (pp. 26–28).

* `IsCanonical`: Definition 2 exactly as printed (agents `Fin n`, items `Fin m` indexed in the
  common IDO order, agent `0` is `a_1`). In particular every item cost is `w_1/2^p`, so a
  canonical instance has no zero-cost item.
* The reduction steps of the proof of Theorem 1, each for an arbitrary instance and an arbitrary
  choice of the WMMS-defining partitions. The paper's `w_1` is the largest weight (weights are
  sorted on p. 5); here it is `wmax`, the largest weight, which is `w_1` for sorted weights.
-/

noncomputable section

namespace ChoresWMMS

open Finset

/-- Definition 2 (pp. 7–8), as printed. Normalized weights: sorted, summing to `1`, each
`w_i = w_1/2^p` (`p ∈ ℕ`); normalized valuations: `v_i(M) = 1` and every `v_i(e) = w_1/2^p`
(`p ∈ ℕ`); IDO: `v_i(e_1) ≥ ⋯ ≥ v_i(e_m)`; proportional: `WMMS_i = w_i`. The instance is also
an instance of the model (`Valid`: positive weights, nonnegative costs). -/
def IsCanonical {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) : Prop :=
  I.Valid ∧
  Antitone I.w ∧ I.Normalized ∧ (∀ i, ∃ p : ℕ, I.w i = I.w 0 / 2 ^ p) ∧
  (∀ i, I.cost i univ = 1) ∧ (∀ i e, ∃ p : ℕ, I.v i e = I.w 0 / 2 ^ p) ∧
  (∀ i, Antitone (I.v i)) ∧
  (∀ i, WMMS I i = I.w i)

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

/-- The largest weight (the paper's `w_1`, weights being sorted decreasingly). -/
def wmax (I : Instance N M) : ℝ :=
  univ.sup' univ_nonempty I.w

/-- Step `I → I₁` (p. 26): every weight is rounded up to `w'_i = w_1/2^p` with
`p = ⌊log_{1/2}(w_i/w_1)⌋`; costs are unchanged. -/
def roundWeights (I : Instance N M) : Instance N M where
  w i := wmax I / (2 : ℝ) ^ ⌊Real.logb (1 / 2) (I.w i / wmax I)⌋
  v := I.v

/-- Step `I₁ → I₂` (p. 27): for every agent `i` and a WMMS-defining partition `B i` of `i`, add
items `e^i_1,…,e^i_n` (here `Sum.inr (i, j)`) with
`v'_i(e^i_j) = WMMS_i/w_i · w_j − v_i(B^i_j)`, worth `0` to every other agent. Original items
(`Sum.inl e`) keep their costs; weights are unchanged. -/
def addWMMSCompensation (I : Instance N M) (B : N → M → N) : Instance N (M ⊕ (N × N)) where
  w := I.w
  v i x :=
    match x with
    | Sum.inl e => I.v i e
    | Sum.inr (i', j) => if i' = i then WMMS I i / I.w i * I.w j - I.cost i (bundle (B i) j)
        else 0

/-- Step `I₂ → I₃` (p. 27): every weight is divided by `∑_l w_l` and agent `i`'s costs are
divided by `v_i(M)`. (When `v_i(M) = 0`, Lean's `x / 0 = 0` makes agent `i`'s rescaled costs
`0`, which are then also all of her original costs.) -/
def rescale (I : Instance N M) : Instance N M where
  w i := I.w i / ∑ l, I.w l
  v i e := I.v i e / I.cost i univ

/-- Step `I₃ → I₄`, the rounding (p. 27): `v'_i(e) = w_1/2^q` with
`q = ⌈log_{1/2}(v_i(e)/w_1)⌉`, the largest power-of-`1/2` multiple of `w_1` not above
`v_i(e)`. The printed formula is undefined at `v_i(e) = 0`; a zero cost stays `0`. -/
def roundDownCost (w₁ x : ℝ) : ℝ :=
  if x = 0 then 0 else w₁ / (2 : ℝ) ^ ⌈Real.logb (1 / 2) (x / w₁)⌉

/-- The compensation data of step `I₃ → I₄` (p. 28) for WMMS-defining partitions `B`: for every
agent `i` and bundle index `j`, `qs i j = [q_1,…,q_l]` are positive integers with
`v_i(B^i_j) − v'_i(B^i_j) = ∑_t w_1/2^{q_t}`. -/
def IsRoundingCompensation (I : Instance N M) (B : N → M → N) (qs : N → N → List ℕ) : Prop :=
  ∀ i j, (∀ q ∈ qs i j, 1 ≤ q) ∧
    ((qs i j).map fun q => wmax I / (2 : ℝ) ^ q).sum =
      I.cost i (bundle (B i) j) - ∑ e ∈ bundle (B i) j, roundDownCost (wmax I) (I.v i e)

/-- The item type of `I₄`: the original items and the compensating items
`M^4_{i,j} = {e^{i,j}_1,…,e^{i,j}_l}`. -/
abbrev RoundedItems (N M : Type) (qs : N → N → List ℕ) : Type :=
  M ⊕ Σ p : N × N, Fin (qs p.1 p.2).length

/-- Step `I₃ → I₄` (pp. 27–28): agent `i`'s cost of each original item is rounded down
(`roundDownCost`), and the compensating item `e^{i,j}_t` costs `w_1/2^{q_t}` to agent `i` and
`0` to every other agent. Weights are unchanged. -/
def roundValues (I : Instance N M) (qs : N → N → List ℕ) :
    Instance N (RoundedItems N M qs) where
  w := I.w
  v i x :=
    match x with
    | Sum.inl e => roundDownCost (wmax I) (I.v i e)
    | Sum.inr ⟨(i', j), t⟩ => if i' = i then wmax I / (2 : ℝ) ^ ((qs i' j).get t) else 0

end ChoresWMMS



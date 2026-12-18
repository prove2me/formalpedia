-- Prove2me | Definitions.hex_42.hex_49.Def_SelDisclosure_Splinters
-- name    : SelDisclosure_Splinters
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:19.796433+00:00
-- url     : https://prove2.me/theorems/424976c5-2ccb-59ef-85b2-6280d9f7be97
-- title:
--   Splintering and merging of experiments, S*, merging outside S*, MLRP
-- statement:
--   **Definition 5.1.** If there are experiments $E=(\mathcal D,\{f_j\})$ and $E'=(\mathcal D',\{f'_j\})$ and a partition $\{P_d\}_{d\in\mathcal D}$ of $\mathcal D'$ with $\sum_{d'\in P_d}f'_j(d')=f_j(d)$ for all $j$ and $d$, then $E'$ **splinters** $E$ and $E$ **merges** $E'$. Also defined: $S^*=\bigcup_{j<k}\arg\max_d f^*_k(d)/f^*_j(d)$; the experiment obtained by **merging all outcomes outside** a set $S$ into one outcome; and **MLRP** of a linearly ordered outcome space: $f^*_k(d')/f^*_j(d')>f^*_k(d)/f^*_j(d)$ for $j<k$, $d<d'$.
--
--   **Formalization Note** The partition is encoded by the map $\pi:\mathcal D'\to\mathcal D$ with blocks $P_d=\pi^{-1}(d)$ (an empty block forces $f_j(d)=0$ for all $j$). Likelihood ratios are in $[0,\infty]$ as for $r_j(k)$. The merged experiment has outcome space $S\cup\{\text{merged}\}$ (`Option S`).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 5, Definition 5.1, p. 21 (PDF 22); Proposition 11 and MLRP, p. 22 (PDF 23)

import Mathlib

namespace SelDisclosure

variable {J : ℕ}

/-- Splintering (Gao, arXiv:2204.07191v3, Definition 5.1, p. 21 (PDF 22)): the experiment
`E' = (𝒟', {f'_j})` splinters `E = (𝒟, {f_j})` (and `E` merges `E'`) if there is a partition
`{P_d}_{d ∈ 𝒟}` of `𝒟'` with `∑_{d' ∈ P_d} f'_j(d') = f_j(d)` for all `j` and `d`. The
partition is encoded by the map `π : 𝒟' → 𝒟` sending each `d'` to the index of its block
(`P_d = π⁻¹(d)`). -/
def Splinters {D D' : Type*} [Fintype D] [Fintype D'] [DecidableEq D]
    (f : Fin J → D → ℝ) (f' : Fin J → D' → ℝ) : Prop :=
  ∃ π : D' → D, ∀ j d, ∑ d' ∈ Finset.univ.filter (fun d' => π d' = d), f' j d' = f j d

/-- The set `S* = ⋃_{j<k} argmax_d f*_k(d)/f*_j(d)` of outcomes that maximally distinguish
some pair of states (Section 5, Proposition 11, p. 22 (PDF 23)); ratios are taken in `[0, ∞]`
as in `distFactor`. -/
def pairArgmaxSet {D : Type*} [Fintype D] (f : Fin J → D → ℝ) : Set D :=
  {d | ∃ j k : Fin J, j < k ∧ ∀ d' : D,
    ENNReal.ofReal (f k d') / ENNReal.ofReal (f j d') ≤
      ENNReal.ofReal (f k d) / ENNReal.ofReal (f j d)}

open Classical in
/-- Merging all outcomes outside `S` into a single outcome (Section 5, Proposition 11,
p. 22 (PDF 23)): the outcome space becomes `Option S`, where `some s` is the outcome `s ∈ S`
and `none` is the merged outcome, with probability `∑_{d ∉ S} f_j(d)`. -/
noncomputable def mergeOutside {D : Type*} [Fintype D] (f : Fin J → D → ℝ) (S : Set D) :
    Fin J → Option S → ℝ :=
  fun j o => match o with
    | some s => f j s
    | none => ∑ d ∈ Finset.univ.filter (fun d => d ∉ S), f j d

/-- The monotone likelihood ratio property of a linearly ordered outcome space
(Section 5, p. 22 (PDF 23)): `f*_k(d') / f*_j(d') > f*_k(d) / f*_j(d)` for all `j < k` and
`d < d'` (ratios in `[0, ∞]`). -/
def MLRP {D : Type*} [LinearOrder D] (f : Fin J → D → ℝ) : Prop :=
  ∀ j k : Fin J, j < k → ∀ d d' : D, d < d' →
    ENNReal.ofReal (f k d) / ENNReal.ofReal (f j d) <
      ENNReal.ofReal (f k d') / ENNReal.ofReal (f j d')

end SelDisclosure



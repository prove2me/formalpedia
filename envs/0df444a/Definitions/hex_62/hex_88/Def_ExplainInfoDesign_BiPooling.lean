-- Prove2me | Definitions.hex_62.hex_88.Def_ExplainInfoDesign_BiPooling
-- name    : ExplainInfoDesign_BiPooling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:23.823325+00:00
-- url     : https://prove2.me/theorems/628862fc-7204-543a-9c4f-03b5f91c4088
-- title:
--   Bi-pooling K-signaling schemes (Definition 2.1)
-- statement:
--   **Definition 2.1** (p. 9). A $K$-signaling scheme $\pi$ is **bi-pooling** if it divides $[0,1]$ into consecutive intervals $[b_{i},b_{i+1}]$, $0=b_0\le b_1\le\dots\le b_n=1$, and for the states of each interval sends one or two signals (randomizing or pooling disconnected parts inside the interval, as in Example 2.1).
--
--   Formally (`IsBiPoolingWith F π n b part`): every signal $s$ belongs to an interval `part s` and is sent ($F$-almost surely) only at states of that interval, and each interval carries at most two signals of positive probability.
-- source:
--   Chen, Lin, Tang and Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, Definition 2.1, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_3c.hex_03.Def_ExplainInfoDesign_Environment

open MeasureTheory Set

namespace ExplainInfoDesign

/-- `π` is bi-pooling with interval structure `(n, b, part)` (Definition 2.1, p. 9): the state
space `[0, 1]` is divided into the consecutive intervals `[b_i, b_{i+1}]`, `0 = b_0 ≤ b_1 ≤ ⋯ ≤
b_n = 1` (`i < n`); every signal `s` belongs to one interval `part s` and is sent (`F`-almost
surely) only at states of that interval; and for the states of each interval the policy sends at
most two signals (of positive probability). Inside an interval the two signals may randomize or
pool disconnected parts, as in Example 2.1. -/
def IsBiPoolingWith (F : Measure ℝ) {K : ℕ} (π : Scheme ℝ K) (n : ℕ) (b : ℕ → ℝ)
    (part : Fin K → Fin n) : Prop :=
  b 0 = 0 ∧ b n = 1 ∧ (∀ i < n, b i ≤ b (i + 1)) ∧
    (∀ s : Fin K, ∀ᵐ θ ∂F, θ ∉ Icc (b (part s)) (b (part s + 1)) → π.sig s θ = 0) ∧
    ∀ i : Fin n, (Finset.univ.filter (fun s : Fin K => part s = i ∧ 0 < sigProb F π s)).card ≤ 2

/-- `π` is a bi-pooling `K`-signaling scheme (Definition 2.1, p. 9). -/
def IsBiPooling (F : Measure ℝ) {K : ℕ} (π : Scheme ℝ K) : Prop :=
  ∃ (n : ℕ) (b : ℕ → ℝ) (part : Fin K → Fin n), IsBiPoolingWith F π n b part

end ExplainInfoDesign



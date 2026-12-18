-- Prove2me | Definitions.hex_af.hex_ba.Def_WinningLimitAverage_GroupBestCommittee
-- name    : WinningLimitAverage_GroupBestCommittee
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:28.763546+00:00
-- url     : https://prove2.me/theorems/afba4f48-38a7-5d76-8cae-d1f1dc4ed516
-- title:
--   Proof of Theorem 3.1, Case 1: best candidates $c_i$, committee $S$, fresh outsider $a_0$ and events $\mathcal A_{i,q}$
-- statement:
--   In the proof of Theorem 3.1 (Case 1) the voters are split into $V_1,\dots,V_k$ and for each $i\in[k]$
--   $$c_i=\arg\max_a\sum_{v\in V_i}s_{v,a},\qquad S=\{c_i: i\in[k]\}.$$
--   The outsider $a_0$'s score vector is relaxed to that of a fresh candidate (independent $\mathrm{Unif}[0,1]$ scores). For the sub-profile $\mathcal P_i=(R_v)_{v\in V_i}$, $a_0\succ_{\mathcal P_i}S=\{v\in V_i: s_{v,a_0}>\max_{c\in S}s_{v,c}\}$ and
--   $$\mathcal A_{i,q}=\{|a_0\succ_{\mathcal P_i}S|\ge q\}.$$
--
--   **Formalization Note** The sample space is the score matrix of the $m$ candidates together with the fresh score vector of $a_0$; all scores are independent $\mathrm{Unif}[0,1]$. The paper writes $s_{a,v}$ for $s_{v,a}$ in the definition of $c_i$. A maximiser exists when $m\ge1$ (`[NeZero m]`); ties, a null event, are broken towards the smallest candidate index.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, proof of Theorem 3.1, printed pp. 13–15, PDF 14–16

import Mathlib
import Definitions.hex_2f.hex_7e.Def_WinningLimitAverage_ScoreModel

namespace WinningLimitAverage

open MeasureTheory

variable {n m k : ℕ}

/-- `∑_{v ∈ V_i} s_{v,a}`, the total score of candidate `a` in voter group `V_i` (proof of
Theorem 3.1, Case 1, printed p. 13, PDF 14). -/
noncomputable def groupScore (s : ScoreMatrix n m) (i : Fin k) (a : Fin m) : ℝ :=
  ∑ v ∈ voterGroup n k i, s v a

open Classical in
/-- The "best" candidate of voter group `V_i`, `c_i := argmax_a ∑_{v ∈ V_i} s_{v,a}` (printed
p. 13, PDF 14).

**Formalization Note** The paper writes `s_{a,v}` for `s_{v,a}` here. A maximiser exists because
there is at least one candidate (`[NeZero m]`); ties (a null event) are broken towards the
smallest candidate index. -/
noncomputable def groupBest [NeZero m] (s : ScoreMatrix n m) (i : Fin k) : Fin m :=
  (Finset.univ.filter fun a => ∀ b, groupScore s i b ≤ groupScore s i a).min' (by
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (groupScore s i) Finset.univ_nonempty
    exact ⟨a, by simpa using fun b => ha b (Finset.mem_univ b)⟩)

/-- The committee `S = {c_i | i ∈ [k]}` of the proof of Theorem 3.1, Case 1 (printed p. 14,
PDF 15). -/
noncomputable def groupCommittee [NeZero m] (s : ScoreMatrix n m) : Finset (Fin m) :=
  Finset.univ.image fun i : Fin k => groupBest s i

/-- The sample space of the proof of Theorem 3.1, Case 1 after the relaxation of printed p. 14
(PDF 15): the score matrix `S` of the `m` candidates together with the score vector
`(s_{v,a_0})_{v ∈ [n]}` of the outsider `a_0`, relaxed to a fresh candidate. -/
abbrev FreshSample (n m : ℕ) : Type := ScoreMatrix n m × (Fin n → ℝ)

/-- The law of `FreshSample`: all `n m + n` scores are independent `Unif[0, 1]`. -/
noncomputable def freshMeasure (n m : ℕ) : Measure (FreshSample n m) :=
  (scoreMeasure n m).prod (Measure.pi fun _ : Fin n => unifIcc)

/-- `a_0 ≻_{𝒫_i} S := {v ∈ V_i : a_0 ≻_{R_v} S}` (printed p. 14, PDF 15) for the committee
`S = groupCommittee`: the voters `v` of `V_i` with `s_{v,a_0} > max_{c ∈ S} s_{v,c}`. -/
noncomputable def freshWins [NeZero m] (k : ℕ) (ω : FreshSample n m) (i : Fin k) :
    Finset (Fin n) :=
  (voterGroup n k i).filter fun v => ∀ c ∈ (groupCommittee (k := k) ω.1), ω.1 v c < ω.2 v

/-- The event `𝒜_{i,q} := {|a_0 ≻_{𝒫_i} S| ≥ q}` (printed p. 15, PDF 16). -/
def eventA [NeZero m] (k : ℕ) (i : Fin k) (q : ℕ) : Set (FreshSample n m) :=
  {ω | q ≤ (freshWins k ω i).card}

end WinningLimitAverage



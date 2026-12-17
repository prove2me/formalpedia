-- Prove2me | Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals
-- name    : StationaryBipMatching_Proposals
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:44.32847+00:00
-- url     : https://prove2.me/theorems/1c3afde9-4b8a-59fa-9b0c-e7ef4af456d5
-- title:
--   Pivotal sampling, Algorithms 1 and 3, ALG(j,Q), independent Markov chains and R_j(w)
-- statement:
--   Pivotal sampling $PS(p)$ of $p\in[0,1]^n$ pivots entries in index order: the current fractional entry with value $a$ meets the next entry with value $v$; if $a+v\le1$ one keeps $a+v$ and the other gets $0$ (the earlier one keeps it with probability $a/(a+v)$), otherwise one gets $1$ and the other keeps $a+v-1$ (the earlier one gets $1$ with probability $(1-v)/(2-a-v)$); a final fractional entry is selected with its value. Uniform numbers drive the coins.
--
--   Algorithms 1 and 3 (correlated proposals): at the arrival of online type $j$, list the available offline nodes by decreasing $r_{i,j}$ (ties by type, then arrival), run $PS$ on the vector of their $p_{i,j}$ (one entry per node, driven by the arrival's fresh coins), and match $j$ to the first proposer. Algorithm 1 uses the (TLPon) probabilities, Algorithm 3 the (TLPoff) ones. $\mathrm{ALG}(j,Q)$ is the expected reward of this step in queue state $Q$ ($Q_i$ copies of type $i$). The independent Markov chains $Q^{\rm ind}$ (Definition 2.5): coordinate $i$ goes up at rate $\lambda_i$ and, from state $n$, down at rate $n(\mu_i+\sum_j\gamma_jp_{i,j})$, independently, started empty. $\mathbb E[\min(1,R_j(w))]$ with $R_j(w)=\sum_{i:r_{i,j}\ge w}p_{i,j}\,\mathrm{Pois}(x_{i,a}/\mu_i)$, independent Poissons. $\mathrm{ALG}_j=\gamma_j\,\mathbb E_{Q\sim\pi^{\rm ind}}[\mathrm{ALG}(j,Q)]$ (p. 9), with $\pi^{\rm ind}$ the product of the $\mathrm{Pois}(x_{i,a}/\mu_i)$ laws. A valid boost function (Observations 3.1–3.3, pp. 10–11) is $b$ continuous and strictly increasing on $[0,\infty)$ with $b(0)=0$ such that for every $\varepsilon\in(0,0.1)$, instance, optimal (TLPon) solution and online type $j$ in Case 1 ($\sum_ix_{i,j}\le(1-\varepsilon)\gamma_j$), Case 2 ($\mathrm{LP\text{-}Gain}_j^{[w,w(1+\varepsilon)]}<(1-\varepsilon)\mathrm{LP\text{-}Gain}_j$ for all $w\ge0$) or Case 3 (some $S$ with $\sum_{i\in S}x_{i,j}\ge\varepsilon\gamma_j$ and $\max_{i\in S}p_{i,j}\le1-\varepsilon$), $\mathrm{ALG}_j\ge(1-1/e+b(\varepsilon))\,\mathrm{LP\text{-}Gain}_j$.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Section 2.2 p. 6 (pivotal sampling, Algorithm 1); Definition 2.5 p. 7; R_j(w) p. 8; Algorithm 3 p. 43

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule
import Definitions.hex_3e.hex_6c.Def_StationaryBipMatching_Chains

/-!
# Pivotal sampling, Algorithms 1 and 3 (correlated proposals), `ALG(j,Q)`, `Q^ind`, `R_j(w)`

AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1:
pivotal sampling `PS(·)` (Section 2.2, p. 6, after [Sri01]); Algorithm 1 (p. 6) and
Algorithm 3 (Appendix E.1, p. 43); `ALG(j,Q)` (Lemma 2.4 and Claim 2.6, pp. 6–7); the
independent Markov chains `Q^ind` (Definition 2.5, p. 7; for Algorithm 3, Appendix E.2, p. 44);
`R_j(w)` (p. 8).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

variable {m k : ℕ}

/-! ### Pivotal sampling -/

/-- State of sequential pivotal sampling: the current fractional entry (index, value) if any, and
the entries selected so far. -/
structure PSState where
  pivot : Option (ℕ × ℝ)
  chosen : Finset ℕ

/-- Entry `i` now carries value `a`: selected at `1`, dropped at `0`, the pivot otherwise. -/
noncomputable def psSettle (chosen : Finset ℕ) (i : ℕ) (a : ℝ) : PSState :=
  if a = 1 then ⟨none, insert i chosen⟩ else if a = 0 then ⟨none, chosen⟩ else ⟨some (i, a), chosen⟩

/-- One pivoting step between the pivot `(i, a)` and the next entry `(idx, v)`, using the uniform
number `u`: if `a + v ≤ 1`, one of the two keeps `a + v` and the other gets `0` (the pivot keeps it
with probability `a/(a+v)`); otherwise one of them gets `1` and the other keeps `a + v − 1` (the
pivot gets `1` with probability `(1−v)/(2−a−v)`). Both rules preserve each marginal. -/
noncomputable def psStep (s : PSState) (idx : ℕ) (v u : ℝ) : PSState :=
  match s.pivot with
  | none => psSettle s.chosen idx v
  | some (i, a) =>
    if a + v ≤ 1 then
      (if u < a / (a + v) then psSettle s.chosen i (a + v) else psSettle s.chosen idx (a + v))
    else
      (if u < (1 - v) / (2 - a - v) then psSettle (insert i s.chosen) idx (a + v - 1)
       else psSettle (insert idx s.chosen) i (a + v - 1))

/-- Pivotal sampling `PS(p)` of a list `p ∈ [0,1]^n` (Section 2.2, p. 6, [Sri01]): entries are
pivoted in index order, entry `l` using the uniform number `u l`; a last fractional pivot is
selected with its remaining value using `u n`. Returns the selected positions. -/
noncomputable def pivotalSample (p : List ℝ) (u : ℕ → ℝ) : Finset ℕ :=
  let s := p.zipIdx.foldl (fun s vi => psStep s vi.2 vi.1 (u vi.2)) (⟨none, ∅⟩ : PSState)
  match s.pivot with
  | none => s.chosen
  | some (i, a) => if u p.length < a then insert i s.chosen else s.chosen

/-- I.i.d. uniform numbers on `[0,1]`. -/
noncomputable def uniformLaw : Measure (ℕ → ℝ) :=
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
    ⟨by simp⟩
  Measure.infinitePi (fun _ : ℕ => (volume : Measure ℝ).restrict (Set.Icc 0 1))

/-! ### Correlated proposals (Algorithms 1 and 3) -/

namespace Market

variable (M : Market m k)

/-- The available nodes sorted by decreasing `r_{i,j}` (Algorithm 1, line 4; Algorithm 3,
line 4); ties by type index, then by identity. -/
noncomputable def proposalOrder (j : Fin k) (L : List (ℕ × Fin m)) : List (ℕ × Fin m) :=
  L.mergeSort fun a b =>
    if M.reward a.2 j = M.reward b.2 j then
      (if a.2 = b.2 then decide (a.1 ≤ b.1) else decide (a.2.val < b.2.val))
    else decide (M.reward a.2 j > M.reward b.2 j)

/-- Lines 4–6 of Algorithms 1 and 3 with proposal probabilities `p`: run pivotal sampling on the
vector of `p_{i,j}`, one entry per available node, in the order above; match `j` to the first
proposer (a proposer of maximum reward; for Algorithm 3, the proposer of smallest label). -/
noncomputable def proposalChoice (p : Fin m → Fin k → ℝ) (j : Fin k) (L : List (ℕ × Fin m))
    (u : ℕ → ℝ) : Option (ℕ × Fin m) :=
  let L' := M.proposalOrder j L
  let S := pivotalSample (L'.map fun a => p a.2 j) u
  if h : S.Nonempty then L'[S.min' h]? else none

/-- The online rule of correlated proposals with proposal probabilities `p`; pivotal sampling uses
the fresh coins of the arrival (the uniforms after the `|L|` per-node coins), so the proposals
are redrawn independently at every online arrival (p. 7, footnote 3). -/
noncomputable def proposalRule (p : Fin m → Fin k → ℝ) : Rule m k :=
  fun j L u => (M.proposalChoice p j L (fun l => u (L.length + l))).map Prod.fst

/-- Algorithm 1 (Correlated Proposals for (TLPon), p. 6), run with the (TLPon) solution `x`. -/
noncomputable def alg1Policy (x : LPSol m k) : MatchingPolicy :=
  rulePolicy M (M.proposalRule (M.pOn x))

/-- Algorithm 3 (Correlated Proposals for (TLPoff), p. 43), run with the (TLPoff) solution `x`. -/
noncomputable def alg3Policy (x : LPSol m k) : MatchingPolicy :=
  rulePolicy M (M.proposalRule (M.pOff x))

end Market

/-- The available nodes of a queue-length vector `q`: `q_i` copies of each type `i`, numbered by
position. -/
def countList (q : Fin m → ℕ) : List (ℕ × Fin m) :=
  ((List.finRange m).flatMap fun i => List.replicate (q i) i).zipIdx.map fun p => (p.2, p.1)

namespace Market

variable (M : Market m k)

/-- The realized reward of lines 4–6 when online type `j` arrives in queue state `q` with
uniforms `u` (`0` when no node proposes). -/
noncomputable def proposalReward (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ)
    (u : ℕ → ℝ) : ℝ :=
  match M.proposalChoice p j (countList q) u with
  | some a => M.reward a.2 j
  | none => 0

/-- `ALG(j,Q)` (p. 6): the expected instantaneous gain when online type `j` arrives in state `q`,
over the randomness of pivotal sampling. -/
noncomputable def proposalGain (p : Fin m → Fin k → ℝ) (j : Fin k) (q : Fin m → ℕ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (M.proposalReward p j q u) ∂uniformLaw

/-- The independent Markov chains `Q^ind` (Definition 2.5, p. 7) for proposal probabilities `p`:
coordinate `i` moves up at rate `λ_i` and, in state `n`, down at rate `n·(μ_i + Σ_j γ_j p_{i,j})`,
independently of the other coordinates; started empty. Channel `(i, 0)` is the birth of `i`,
channel `(i, 1)` its death. -/
noncomputable def indSystem (p : Fin m → Fin k → ℝ) : JumpSystem (Fin m → ℕ) (m * 2) where
  initial := fun _ => 0
  rate s c :=
    if (finProdFinEquiv.symm c).2 = 0 then M.offRate (finProdFinEquiv.symm c).1
    else (s (finProdFinEquiv.symm c).1 : ℝ) *
      (M.patience (finProdFinEquiv.symm c).1 +
        ∑ j, M.onRate j * p (finProdFinEquiv.symm c).1 j)
  next s c :=
    if (finProdFinEquiv.symm c).2 = 0 then
      Function.update s (finProdFinEquiv.symm c).1 (s (finProdFinEquiv.symm c).1 + 1)
    else Function.update s (finProdFinEquiv.symm c).1 (s (finProdFinEquiv.symm c).1 - 1)

/-- `E[min(1, R_j(w))]` (p. 8), where `R_j(w) = Σ_{i : r_{i,j} ≥ w} p_{i,j} · Pois(x_{i,a}/μ_i)`
with independent Poisson variables. -/
noncomputable def expMinR (x : LPSol m k) (j : Fin k) (w : ℝ) : ℝ :=
  ∫ n : Fin m → ℕ, min 1 (∑ i ∈ Finset.univ.filter (fun i => w ≤ M.reward i j),
      M.pOn x i j * (n i : ℝ))
    ∂(Measure.pi fun i => poissonMeasure (x.abandon i / M.patience i).toNNReal)

/-- `ALG_j = γ_j · E_{Q∼π^ind}[ALG(j,Q)]` (Notation, p. 9): the stationary reward of Algorithm 1
(run with `x`) from matches to `j` under the independent Markov chains, whose stationary law
`π^ind` is the product of the `Pois(x_{i,a}/μ_i)` laws (Corollary 2.7). -/
noncomputable def algJ (x : LPSol m k) (j : Fin k) : ℝ≥0∞ :=
  ENNReal.ofReal (M.onRate j) * ∑' q : Fin m → ℕ,
    ENNReal.ofReal (∏ i, (poissonMeasure (x.abandon i / M.patience i).toNNReal).real {q i}) *
      M.proposalGain (M.pOn x) j q

end Market

/-- A boost function of Observations 3.1–3.3 (pp. 10–11; proofs in Appendix D.1, pp. 32–35):
`b` is continuous and strictly increasing on `[0,∞)` with `b(0) = 0` (`IsBoost`), and for every
`ε ∈ (0, 0.1)`, every instance, every optimal (TLPon) solution `x` and every online type `j` in
Case 1 (`Σ_i x_{i,j} ≤ (1−ε)·γ_j`, Observation 3.1), Case 2 (`LP-Gain_j^{[w,w(1+ε)]} <
(1−ε)·LP-Gain_j` for every `w ≥ 0`, Observation 3.2) or Case 3 (some `S ⊆ I` with
`Σ_{i∈S} x_{i,j} ≥ ε·γ_j` and `max_{i∈S} p_{i,j} ≤ 1 − ε`, Observation 3.3),
`ALG_j ≥ (1 − 1/e + b(ε))·LP-Gain_j`. This is the "same continuous boost function `b(·)`" the
paper fixes on p. 11 and through which Definition 3.4 defines `ε' = b⁻¹(2ε)`. -/
def IsValidBoost (b : ℝ → ℝ) : Prop :=
  IsBoost b ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 10 →
    ∀ (m' k' : ℕ) (M : Market m' k') (x : LPSol m' k'), M.IsTLPonOptimal x → ∀ j : Fin k',
      (∑ i, x.edge i j ≤ (1 - ε) * M.onRate j ∨
        (∀ w : ℝ, 0 ≤ w → M.lpGainBand x j w (w * (1 + ε)) < (1 - ε) * M.lpGainSet x {j}) ∨
        (∃ S : Finset (Fin m'), ε * M.onRate j ≤ ∑ i ∈ S, x.edge i j ∧
          ∀ i ∈ S, M.pOn x i j ≤ 1 - ε)) →
      ENNReal.ofReal ((1 - 1 / Real.exp 1 + b ε) * M.lpGainSet x {j}) ≤ M.algJ x j

end StationaryBipMatching



-- Prove2me | Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance
-- name    : OnlineListLabeling_BlockImbalance
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T19:33:42.604249+00:00
-- url     : https://prove2.me/theorems/92e8f1f6-696e-5499-a1e4-22cf97b006be
-- title:
--   Circular blocks and lower-bound edit experiments
-- statement:
--   At each dyadic size $j$, use all circular length-$j$ blocks. A block contributes the absolute difference in its half densities when its density is at least $1-c\varepsilon$, and contributes zero otherwise. Its potential is the square of the positive part of its density above that cutoff. The module supplies the configuration and distribution averages and the expected total cost of a random-rank insertion followed by deletion of the maximum rank.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 15, §6 and §§6.1–6.2, definitions before Proposition 19 and before Lemma 22. https://arxiv.org/pdf/2203.02763v3#page=16

import Definitions.hex_ad.hex_0d.Def_OnlineListLabeling_Layouts

namespace OnlineListLabeling

def scales (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.log2 m - 2)).image (fun k => 2 ^ k)

noncomputable def occupiedSlots {m n : ℕ} (a : Layout m n) : Finset ℕ :=
  Finset.univ.image fun i => (a i).val

noncomputable def blockDensity {m n : ℕ} (a : Layout m n) (j start : ℕ) : ℝ :=
  ((Finset.univ.filter fun i : Fin j => (start + i.val) % m ∈ occupiedSlots a).card : ℝ) / j

noncomputable def adjustedImbalance {m n : ℕ} (a : Layout m n) (c ε : ℝ) (j start : ℕ) : ℝ :=
  if 1 - c * ε ≤ blockDensity a j start then
    |blockDensity a (j / 2) start - blockDensity a (j / 2) (start + j / 2)|
  else 0

noncomputable def meanImbalance {m n : ℕ} (a : Layout m n) (c ε : ℝ) (j : ℕ) : ℝ :=
  mean fun start : Fin m => adjustedImbalance a c ε j start

noncomputable def blockPotential {m n : ℕ} (a : Layout m n) (c ε : ℝ) (j start : ℕ) : ℝ :=
  (max 0 (blockDensity a j start - (1 - c * ε))) ^ 2

noncomputable def lawImbalance {m ceiling : ℕ} (A : HistoryIndependent m ceiling)
    {n : ℕ} (h : n + 1 ≤ ceiling) (c ε : ℝ) (j : ℕ) : ℝ :=
  expectation (A.marginal n (Nat.le_trans (Nat.le_succ n) h)) fun a => meanImbalance a c ε j

noncomputable def reciprocalImbalanceSum {m ceiling : ℕ} (A : HistoryIndependent m ceiling)
    {n : ℕ} (h : n + 1 ≤ ceiling) (c ε : ℝ) : ℝ :=
  ∑ j ∈ scales m, (lawImbalance A h c ε j + 1 / (j : ℝ))⁻¹

noncomputable def reciprocalCubeRoot (m : ℕ) : ℝ :=
  (m : ℝ) ^ (-(1 : ℝ) / 3)

def lowerDensity (m n : ℕ) (ε : ℝ) : Prop :=
  (n : ℝ) = (1 - ε) * m

noncomputable def randomPairCost {m ceiling : ℕ} (A : HistoryIndependent m ceiling)
    {n : ℕ} (h : n + 1 ≤ ceiling) : ℝ :=
  mean (A.insertCost h) + A.deleteCost h (Fin.last n)

/-- One-based integral ranks between n/4 and n/2, inclusive. -/
def middleRanks (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun r => n ≤ 4 * (r.val + 1) ∧ 2 * (r.val + 1) ≤ n

noncomputable def middlePairCost {m ceiling : ℕ} (A : HistoryIndependent m ceiling)
    {n : ℕ} (h : n + 1 ≤ ceiling) : ℝ :=
  (∑ r ∈ middleRanks n, A.insertCost h r) / (middleRanks n).card + A.deleteCost h (Fin.last n)

end OnlineListLabeling



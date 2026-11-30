-- Prove2me | Definitions.hex_a2.hex_0c.Def_WeightedThreeSetPacking_Main_AlgorithmFueled
-- name    : WeightedThreeSetPacking_Main_AlgorithmFueled
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:39:13.283543+00:00
-- url     : https://prove2.me/theorems/a20c6d93-31d1-5f2f-b7d6-fbae6aea1190
-- title:
--   Tong–Xu algorithm with explicit polynomial search fuel
-- statement:
--   A variant of the Tong–Xu algorithm (`tongXuAlgorithm`) in which every local search gets an explicit polynomial fuel. Everything else is identical.
--
--   1. **Phase II.** The local search inside the scaled Berman routine on an auxiliary family $\mathcal E$ runs with fuel $121|\mathcal E|^3+1$. Its scaled weights are integers in $[1,11|\mathcal E|]$, so the squared potential of a packing is at most $121|\mathcal E|^3$.
--   2. **Phase I.** In the polynomial wrapper with $n=|\mathcal S|$ input sets, the residual square local search runs with fuel $3n^5+1$. The scaled weights $\bar w=\lfloor\lambda w\rfloor$ satisfy $0\le\bar w\le n^2/(\alpha-1)$. A packing therefore has squared potential at most $n^5/(\alpha-1)^2<3n^5$, and each square improvement raises this integer potential by at least $1$.
--
--   The variant serves to separate the paper's iteration-count argument from the Turing-machine implementation. The original definition uses the exponential fuel $2^{|\mathcal E|}$, which merely guarantees termination.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, §4.3, pp. 25–26 (iteration bounds n^5/(α−1)^2 for Phase I; polynomial Phase II via η = 1/11 scaling)

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm

namespace WeightedThreeSetPacking.Main
noncomputable section
open Classical

/-- `scaledBerman` with the explicit polynomial fuel `121 |E|³ + 1` for its local search
(Tong and Xu, §4.2–4.3: scaled weights are integers in `[1, 11|E|]`, so the squared
potential of a packing is at most `121 |E|³`). Otherwise identical to `scaledBerman`. -/
def scaledBermanFueled (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Finset (Finset ℕ) :=
  if E = ∅ then ∅ else
  let scale := (11 * E.card : ℝ) / hyperWeight w (hyperGreedy E w)
  let scaled := fun F => (⌊scale * w F⌋ : ℝ)
  let surviving := E.filter fun F => 0 < scaled F
  hyperSearch surviving scaled (121 * E.card ^ 3 + 1) (hyperGreedy surviving scaled)

/-- `selectedRepairs` using `scaledBermanFueled`. -/
def selectedRepairsFueled {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (sets : V → Finset ℕ) : Finset (Finset V) :=
  (scaledBermanFueled (auxiliaryFamily D sets) (auxiliaryWeight D sets)).image
    (representative D sets)

/-- `repairedPacking` using `selectedRepairsFueled`. -/
def repairedPackingFueled {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (sets : V → Finset ℕ) : Finset V :=
  (D.A \ (selectedRepairsFueled D sets).biUnion (fun X => neighbors D X D.A)) ∪
    (selectedRepairsFueled D sets).biUnion id

/-- Phase I with an explicit fuel. -/
def phaseOneFueled (fuel : ℕ) (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    Finset (Finset ℕ) :=
  squareSearch (3 * s₀) E w fuel (hyperGreedy E w)

/-- The two-phase core with an explicit Phase I fuel and the fueled Phase II. -/
def twoPhaseCoreFueled (fuel : ℕ) (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    Finset (Finset ℕ) :=
  (repairedPackingFueled (familyAnalysis E w (phaseOneFueled fuel E w)) Subtype.val).image
    Subtype.val

/-- `wrapperCandidate` whose core runs Phase I with fuel `3 n⁵ + 1`, `n = |E|`
(Tong and Xu, §4.3: the scaled weights are at most `n²/(α-1)`, so a residual
Phase I run performs at most `n⁵/(α-1)² < 3 n⁵` square improvements). -/
def wrapperCandidateFueled (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (F : Finset ℕ) :
    Finset (Finset ℕ) :=
  let SF := residualFamily E F
  if SF = ∅ then {F} else
  let zeta := (targetRatio - 1) / (E.card : ℝ)
  let lam := (E.card : ℝ) / (zeta * hyperWeight w (hyperGreedy SF w))
  let wbar : Finset ℕ → ℝ := fun H => (⌊lam * w H⌋ : ℝ)
  insert F (twoPhaseCoreFueled (3 * E.card ^ 5 + 1) (SF.filter fun H => 0 < wbar H) wbar)

/-- `wrapperPacking` over the fueled candidates. -/
def wrapperPackingFueled (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Finset (Finset ℕ) :=
  ((E.toList.mergeSort (fun F H => decide (Encodable.encode F ≤ Encodable.encode H))).map
    (wrapperCandidateFueled E w)).foldl
    (fun best P => if hyperWeight w best < hyperWeight w P then P else best) ∅

/-- The Tong–Xu algorithm with every local search given an explicit polynomial fuel. -/
def tongXuAlgorithmFueled (I : Input) : List (List ℕ) :=
  (I.entries.filter fun e =>
    decide (e.ground.toFinset ∈ wrapperPackingFueled I.family I.weight)).map InputEdge.ground

end
end WeightedThreeSetPacking.Main



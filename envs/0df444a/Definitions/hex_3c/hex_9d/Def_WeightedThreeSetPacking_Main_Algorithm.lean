-- Prove2me | Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm
-- name    : WeightedThreeSetPacking_Main_Algorithm
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:04:09.69503+00:00
-- url     : https://prove2.me/theorems/3c9debbd-e0d2-48c1-b97e-1906a5378e4a
-- title:
--   Tong–Xu two-phase algorithm with polynomial wrapper (Algorithms 1–2)
-- statement:
--   The deterministic algorithm of Tong and Xu (Algorithms 1 and 2), stated as a function from encoded inputs to output lists of sets.
--
--   1. **Phase I (square local search).** Starting from the greedy packing in nonincreasing weight order, repeatedly apply a square-improving $s_0$-exchange. Such an exchange takes a packing $X\subseteq\mathcal S\setminus A$ with $|X|\le 3s_0$ and $w^2(X)>w^2(N(X,A))$, and replaces $A$ by $(A\setminus N(X,A))\cup X$. The first exchange in a fixed encoding order is chosen. The fuel $2^{|\mathcal S|}$ bounds the number of steps.
--   2. **Phase II (compatible repairs).** Apply the published repair routine `repairedPacking` to the conflict graph of $\mathcal S$ with current packing $A$. This routine performs the scaled Berman search on the auxiliary weighted $9$-set packing instance of positive-gain repairs with $|X|\le3$.
--   3. **Wrapper (Algorithm 2).** For every $F\in\mathcal S$, let $\mathcal S_F=\{H\in\mathcal S: H\cap F=\emptyset\}$. If $\mathcal S_F=\emptyset$, the candidate is $\{F\}$. Otherwise let $P_0$ be the greedy packing of $\mathcal S_F$, and put $\zeta=(\alpha-1)/n$ and $\lambda=n/(\zeta\,w(P_0))$, where $n=|\mathcal S|$ and $\alpha=1.6908$. Run Phases I–II on the members of $\mathcal S_F$ with positive scaled weight $\bar w=\lfloor\lambda w\rfloor$; the candidate is $\{F\}$ together with this output.
--   4. **Output.** Return a candidate of maximum original weight $w$; ties are broken by a fixed encoding order, and an empty input returns the empty packing. Finally, list the input records whose sets are selected, in input order.
--
--   Every tie-break is canonical: lists of finite sets are sorted by their injective `Encodable` codes. The output is therefore a well-defined function of the input. These definitions assert no approximation or running-time property.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, Algorithm 1 (p. 11), Phase I/II (pp. 10–12), Algorithm 2 and §4.3 (pp. 24–26)

import Definitions.hex_b0.hex_b3.Def_WeightedThreeSetPacking_Main_Input
import Definitions.hex_22.hex_4e.Def_WeightedThreeSetPacking_Main_Repairs

namespace WeightedThreeSetPacking.Main
noncomputable section
open Classical

/-- Phase I (Tong and Xu, §4, p. 10): bounded square local search on a set family.
At each step the first (in a fixed encoding order) packing `X ⊆ E \ P` with
`|X| ≤ bound` whose squared weight strictly exceeds that of its inclusive
neighborhood `N(X, P)` is exchanged in. The fuel bounds the number of steps. -/
def squareSearch (bound : ℕ) (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) :
    ℕ → Finset (Finset ℕ) → Finset (Finset ℕ)
  | 0, P => P
  | fuel+1, P =>
    let ordered := (E \ P).powerset.toList.mergeSort
      (fun X Y => decide (Encodable.encode X ≤ Encodable.encode Y))
    let next := ordered.find? (fun X => decide (
      X.card ≤ bound ∧ HyperMatchDelay.Batching.IsMatching E X ∧
      hyperWeight (fun F => w F ^ 2) (hyperNeighbors X P) <
        hyperWeight (fun F => w F ^ 2) X))
    match next with
    | none => P
    | some X => squareSearch bound E w fuel ((P \ hyperNeighbors X P) ∪ X)

/-- Phase I output: greedy initialization followed by square-improving
`s₀`-exchanges (at most `3 s₀` entering sets). -/
def phaseOne (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Finset (Finset ℕ) :=
  squareSearch (3 * s₀) E w (2 ^ E.card) (hyperGreedy E w)

/-- The conflict graph of a set family: distinct members are adjacent iff they intersect. -/
def familyGraph (E : Finset (Finset ℕ)) : SimpleGraph {F // F ∈ E} where
  Adj u v := u ≠ v ∧ ¬ Disjoint u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The weighted conflict graph of `E` with current packing `A`. The comparison
packing and center fields are placeholders: Phase II never reads them. -/
def familyAnalysis (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (A : Finset (Finset ℕ)) :
    Analysis {F // F ∈ E} where
  graph := familyGraph E
  w := fun u => w u.1
  A := Finset.univ.filter fun u => u.1 ∈ A
  O := ∅
  center := id

/-- Algorithm 1 (Tong and Xu, p. 11): Phase I followed by the Phase II compatible repairs. -/
def twoPhaseCore (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Finset (Finset ℕ) :=
  (repairedPacking (familyAnalysis E w (phaseOne E w)) Subtype.val).image Subtype.val

/-- The target ratio `α = 1.6908`. -/
def targetRatio : ℝ := 4227 / 2500

/-- `S_F`: the members of `E` disjoint from `F`. -/
def residualFamily (E : Finset (Finset ℕ)) (F : Finset ℕ) : Finset (Finset ℕ) :=
  E.filter fun H => Disjoint H F

/-- Algorithm 2 (Tong and Xu, p. 25), candidate for a fixed first set `F`:
`{F}` if `S_F = ∅`; otherwise `{F} ∪ P_F`, where `P_F` is the two-phase core run on
`S_F` with weights `⌊λ w⌋`, `λ = n / (ζ w(P₀))`, `ζ = (α - 1)/n`, `P₀` the greedy
packing of `S_F`, after deleting zero-weight sets. -/
def wrapperCandidate (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (F : Finset ℕ) :
    Finset (Finset ℕ) :=
  let SF := residualFamily E F
  if SF = ∅ then {F} else
  let zeta := (targetRatio - 1) / (E.card : ℝ)
  let lam := (E.card : ℝ) / (zeta * hyperWeight w (hyperGreedy SF w))
  let wbar : Finset ℕ → ℝ := fun H => (⌊lam * w H⌋ : ℝ)
  insert F (twoPhaseCore (SF.filter fun H => 0 < wbar H) wbar)

/-- Algorithm 2 (Tong and Xu, p. 25): the candidate of maximum original weight
(first in a fixed encoding order among ties); the empty family returns `∅`. -/
def wrapperPacking (E : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) : Finset (Finset ℕ) :=
  ((E.toList.mergeSort (fun F H => decide (Encodable.encode F ≤ Encodable.encode H))).map
    (wrapperCandidate E w)).foldl
    (fun best P => if hyperWeight w best < hyperWeight w P then P else best) ∅

/-- The algorithm on encoded inputs: the input records whose sets are selected,
in input order. -/
def tongXuAlgorithm (I : Input) : List (List ℕ) :=
  (I.entries.filter fun e => decide (e.ground.toFinset ∈ wrapperPacking I.family I.weight)).map
    InputEdge.ground

end
end WeightedThreeSetPacking.Main



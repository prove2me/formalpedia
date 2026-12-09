-- Prove2me | Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds
-- name    : DynApproxIdx_Main_NativeReplayBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:04:43.18253+00:00
-- url     : https://prove2.me/theorems/ba56ff1b-e96a-52b7-bff9-b46f4a50b94b
-- title:
--   Separate refinement, instruction, and occupied-cell bounds for the concrete FIFO supervisor
-- statement:
--   State behavioral refinement, additive instruction metering, and the independent resident-cell accounting of one particular finite native replay program. Time uses actual source jobs and the measured retirement. Source-bank space enters additively. The chronological demand and the physical machine are fixed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Native realization of two-phase replay.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks

/-- Fixed native source-instruction quota for each round of background startup. -/
noncomputable def initialSteps (K : ℝ) : ℕ := 32*(⌈K⌉₊+1)

/-- The hypotheses on the input source and background FIFO in the compiler statement. -/
def SourceLimit (c : ℝ) (e : ℕ) (K : ℝ) (d : ℕ) (R : Program) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ w : ℕ,
    d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ w →
    ∀ (η : ℕ→BitVec w) (i : ℕ), i ≤ τ.length → ∀ st,
    opStart R η [k,s] (τ.map Op.words) i=some st → ∀ n : ℕ,
    (n:ℕ∞) ≤ time R η st → LeReal (usedCells (run R η st n)) (K*s*scaleWork c e k s)

def Flushes (cap : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ u ≤ σ.length,
    let q:=phaseLength (prefixSize k σ u)
    replayQueues k σ u cap q=(copyScript k σ u (u+q) q,[])

def CurrentCopies (k : ℕ) (σ : List Op) (d w j : ℕ) : Prop :=
  ScriptAdmissible k σ d w (j-1) (liveScript k σ j) ∧ ScriptAdmissible k σ d w (j-1) (backgroundScript k σ j)

def SourceJobTimes (R : Program) {w : ℕ} (η : ℕ→BitVec w) (k s : ℕ) (τ : List Op) (initial edit : ℝ) : Prop :=
  LeReal (opTime R η [k,s] (τ.map Op.words) 0) initial ∧
  ∀ i o, τ[i]?=some o → keepsOp false o=true → LeReal (opTime R η [k,s] (τ.map Op.words) (i+1)) edit

def SourceJobCells (R : Program) {w : ℕ} (η : ℕ→BitVec w) (k s : ℕ) (τ : List Op) (cells : ℝ) : Prop :=
  ∀ i ≤ τ.length, ∀ st, opStart R η [k,s] (τ.map Op.words) i=some st → ∀ n : ℕ,
    (n:ℕ∞) ≤ time R η st → LeReal (usedCells (run R η st n)) cells

/-- Qualitative refinement of the actual linked native machine. On terminating
virtual lanes its concrete next-coin oracle eventually stops requesting words. -/
def LaneRefinement (c : ℝ) (e cap : ℕ) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program), 0 < K → SourceLimit c e K d R → ∃ cw : ℕ,
    ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w, cw*widthReq k σ ≤ w → ∀ j ≤ σ.length,
    CurrentCopies k σ d w j → let A:=liveScript k σ j; let s:=prefixSize k σ A.start;
    let ask:=oracle R cap (initialSteps K) k σ j w; let start:=initialCursor w k;
    let L:=program R cap (initialSteps K);
    ∀ ω v, DemandMatches (pairedLaneDemand ask start) ω v →
      (∀ i κ pat out, j=i+1 → σ[i]?=some (.qry κ pat) → bankOutput L ω [k] (σ.map Op.words) j=some out →
        opOutput R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length=some out) ∧
      (lanesFinish R k d w v → ∃ r, ask (virtualLanes ask start v r).state=none)

/-- Time-only accounting with an additive phase-clock and snapshot overhead.
Queries and edit jobs are charged to the source instruction counters of their
own lanes; reclamation is charged to the actual retired bank's measured size. -/
def InstructionCharge (c : ℝ) (e cap : ℕ) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program), 0 < K → SourceLimit c e K d R → ∃ (C : ℝ) (cw : ℕ), 0 ≤ C ∧
    ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w, cw*widthReq k σ ≤ w → ∀ j ≤ σ.length,
    CurrentCopies k σ d w j → let A:=liveScript k σ j; let B:=backgroundScript k σ j;
    let s:=prefixSize k σ A.start; let t:=prefixSize k σ B.start; let q:=phaseLength t; let r:=j-1-B.start;
    let L:=program R cap (initialSteps K);
    ∀ ω v, DemandMatches (demand R cap (initialSteps K) k σ j w) ω v → lanesFinish R k d w v →
    let m:=retiredCells L ω k σ B.start;
    ∀ U V Q : ℝ, K ≤ U → K ≤ V → 0 ≤ Q →
      SourceJobTimes R (laneWords A.tag v) k s A.history (K*s) U →
      SourceJobTimes R (laneWords B.tag v) k t B.history (K*t) V →
      (∀ i κ pat, j=i+1 → σ[i]?=some (.qry κ pat) →
        LeReal (opTime R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
      ∃ st steps, bankStart L ω [k] (σ.map Op.words) j=some st ∧ BankCompleted L (bankRun L ω st steps) ∧
        (∀ a < steps, ¬BankCompleted L (bankRun L ω st a)) ∧
        (steps:ℝ) ≤ C*(1+(Nat.clog 2 (nAt k σ j):ℝ)+(if j=0 then (2:ℝ)^k else 1)*(U+V)+Q+
          ((sweptSlots m q (r+1)-sweptSlots m q r:ℕ):ℝ))

/-- Space-only accounting for suspended source banks, the deterministic snapshot,
the pending FIFO, and the shrinking retired bank. Each source bank enters with
coefficient one. This includes partial runs before any external input boundary. -/
def ResidentCharge (c : ℝ) (e cap : ℕ) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program), 0 < K → SourceLimit c e K d R → ∃ (D H : ℝ) (cw : ℕ), 0 ≤ D ∧ 0 ≤ H ∧
    ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w, cw*widthReq k σ ≤ w → ∀ j ≤ σ.length,
    CurrentCopies k σ d w j → let A:=liveScript k σ j; let B:=backgroundScript k σ j;
    let s:=prefixSize k σ A.start; let t:=prefixSize k σ B.start; let b:=retiringScale k σ B.start;
    let q:=phaseLength t; let r:=j-1-B.start; let L:=program R cap (initialSteps K);
    ∀ ω v, DemandMatches (demand R cap (initialSteps K) k σ j w) ω v → lanesFinish R k d w v →
    let m:=retiredCells L ω k σ B.start;
    BankTrace L ω [k] (σ.map Op.words) j
      (fun i z=>(z:ℝ) ≤ H*(1+(nAt k σ i:ℝ)+K*(nAt k σ i:ℝ)*scaleWork c e k (nAt k σ i))) ∧
    (m:ℝ) ≤ H*(1+b+K*b*scaleWork c e k b) ∧
    ∀ S T : ℝ, SourceJobCells R (laneWords A.tag v) k s A.history S →
      SourceJobCells R (laneWords B.tag v) k t B.history T → ∀ st,
      bankStart L ω [k] (σ.map Op.words) j=some st → ∀ a,
      (∀ u < a, ¬BankCompleted L (bankRun L ω st u)) →
      ((bankRun L ω st a).cells.support.card:ℝ) ≤ D*(1+(nAt k σ j:ℝ))+S+T+((m-sweptSlots m q r:ℕ):ℝ)

end DynApproxIdx.Main.NativeFIFO



-- Prove2me | Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges
-- name    : DynApproxIdx_Main_PhaseOperationCharges
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:59:40.196482+00:00
-- url     : https://prove2.me/theorems/b11117c5-16af-5013-82c9-be06cbeb93d2
-- title:
--   Uniform native resource charges restricted to specified operation indices
-- statement:
--   The first external operation meets the uniform compiled instruction bound on every matched history satisfying its source budgets. The constant and width factor are independent of the edit threshold, the future sequence and the machine width.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Bootstrap accounting in the phased transformation.

import Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds
namespace DynApproxIdx.Main.NativeFIFO
open DynBrooks

/-- The compiler instruction budget restricted to the specified operation indices. -/
def InstructionChargeOn (c : ℝ) (e cap : ℕ) (bucket : ℕ→Prop) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program), 0 < K → SourceLimit c e K d R → ∃ (C : ℝ) (cw : ℕ), 0 ≤ C ∧
    ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w, cw*widthReq k σ ≤ w → ∀ j ≤ σ.length, bucket j →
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


/-- The compiler memory budget restricted to the specified operation indices. -/
def ResidentChargeOn (c : ℝ) (e cap : ℕ) (bucket : ℕ→Prop) : Prop :=
  ∀ (K : ℝ) (d : ℕ) (R : Program), 0 < K → SourceLimit c e K d R → ∃ (D H : ℝ) (cw : ℕ), 0 ≤ D ∧ 0 ≤ H ∧
    ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ w, cw*widthReq k σ ≤ w → ∀ j ≤ σ.length, bucket j →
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



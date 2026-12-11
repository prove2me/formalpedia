-- Prove2me | Definitions.hex_d2.hex_86.Def_DynApproxIdx_Main_NativeAssembleFixedScale
-- name    : DynApproxIdx_Main_NativeAssembleFixedScale
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:32:18.685932+00:00
-- url     : https://prove2.me/theorems/d2861c13-21ee-5440-989b-bbfa6ddc7e2d
-- title:
--   Derive the fixed-scale trace invariant from the actual operation handlers
-- statement:
--   The fixed-scale dispatcher and its native handlers supply all operation traces, exact results and the common time guarantee required by the index contract.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_8d.hex_8d.Def_DynApproxIdx_Main_NativeOperationCompletion
import Definitions.hex_d9.hex_6e.Def_DynApproxIdx_Main_FixedScaleOperationDispatch

namespace DynApproxIdx.Main.NativeAssembleFixedScale
open DynBrooks
open FixedScaleDispatch (machine startPc endPc Header Result charge overhead widthD)
open NativeRestrictedTrace (Trace MachineContract OperationResult)

def RunHandler {w : ℕ} (R : Program) (η : ℕ→BitVec w) (I : ℕ → Config w → Prop) (i k : ℕ)
    (T : List ℕ) (o : Op) (space budget : ℝ) (good : Prop) (u : Config w) : Prop :=
  ∃ (cost : ℕ) (out : List ℕ),let d:=run R η u cost
    IsCompleted R d ∧ (∀j<cost,¬IsCompleted R (run R η u j)) ∧
    (∀j≤cost,LeReal (usedCells (run R η u j)) space) ∧
    I (i+1) d ∧ d.output=u.output++out ∧ OperationResult k T o out ∧
    (good → (cost : ℝ)≤budget)

structure Handlers {w : ℕ} (R : Program) (η : ℕ→BitVec w) (I : ℕ → Config w → Prop)
    (e upd hard k i : ℕ) (o : Op) (T : List ℕ) (space budget : ℝ) (good : Prop) (c : Config w) : Prop where
  update : (∀κ pat,o≠.qry κ pat) → ∀ u,
    Result e upd hard o k i T [] (feed c o.words) u →
    RunHandler R η I i k T o space (budget-(overhead+4*charge k T.length o : ℝ)) good u
  query : ∀κ pat,o=.qry κ pat → directCount k T.length pat.length κ=none → ∀u,
    Result e upd hard o k i T [] (feed c o.words) u →
    RunHandler R η I i k T o space (budget-(overhead+4*charge k T.length o : ℝ)) good u
  direct : ∀κ pat count,o=.qry κ pat → directCount k T.length pat.length κ=some count → ∀u,
    Result e upd hard o k i T [] (feed c o.words) u →
    I (i+1) u ∧ (good → (overhead+4*charge k T.length o : ℝ)≤budget)

def Conditions (c : ℝ) (e : ℕ) (b : ℝ) (levels power : ℕ) (update query : ℕ→Program) (K : ℝ) (d : ℕ) : Prop :=
  let R:=machine levels power update query
  let entry:=startPc levels power
  let upd:=endPc entry
  let hard:=upd+(update upd).length
  0<K ∧ 8*(widthD+1)≤d ∧ R[entry]?=some (.read 0) ∧
  ∀ (k : ℕ),1≤k → ∀ (s : ℕ) (σ : List Op),RestrictedSeq k s σ →
    ∀ w : ℕ,d*Nat.clog 2 (s+maxLen k σ+maxWord σ+3)≤w →
    let L:=Real.logb 2 s
    let F:=c^k*L^k/(Nat.factorial k : ℝ)
    let space:=K*s*F*L^e
    ∃ (good : Set (ℕ→BitVec w)) (I : (ℕ→BitVec w)→ℕ → Config w → Prop),
      coinMeasure w goodᶜ≤ENNReal.ofReal ((s : ℝ)^(-b)) ∧
      (∀η,∃ (t : ℕ) (v : Config w),Trace R η (initConfig w [k,s]) v space t ∧
        I η 0 v ∧ (η∈good → (t : ℝ)≤K*s)) ∧
      ∀ η i o v,σ[i]?=some o → I η i v →
        v.pc=entry ∧ Header v k (textAt σ i).length i ∧ LeReal (usedCells v+overhead) space ∧
        Handlers R η (I η) entry upd hard k i o (textAt σ i) space (K*(F+queryCharge k σ i)*L^e) (η∈good) v

def Spec : Prop :=
  ∀ (c : ℝ) (e : ℕ) (b : ℝ) (levels power : ℕ) (updates queries : ℕ→Program) (K : ℝ) (d : ℕ),
    Conditions c e b levels power updates queries K d →
    MachineContract c e b (machine levels power updates queries) K d
end DynApproxIdx.Main.NativeAssembleFixedScale



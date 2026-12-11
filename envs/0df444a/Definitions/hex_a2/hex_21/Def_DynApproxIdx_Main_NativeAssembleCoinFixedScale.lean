-- Prove2me | Definitions.hex_a2.hex_21.Def_DynApproxIdx_Main_NativeAssembleCoinFixedScale
-- name    : DynApproxIdx_Main_NativeAssembleCoinFixedScale
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:48:37.385906+00:00
-- url     : https://prove2.me/theorems/a2213f25-6241-5e1a-b6de-66654f66981f
-- title:
--   Assemble the fixed-scale operation traces with the real dispatcher coin cursor
-- statement:
--   The active update and query handlers receive a physical dispatcher handoff with the original coin position and the actual space bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d2.hex_86.Def_DynApproxIdx_Main_NativeAssembleFixedScale

namespace DynApproxIdx.Main.NativeAssembleCoinFixedScale
open DynBrooks
open FixedScaleDispatch (machine startPc endPc Header Result charge overhead widthD)
open NativeRestrictedTrace (Trace MachineContract OperationResult)

open NativeAssembleFixedScale (RunHandler)
open FixedScaleController (header)

def Handoff {w : ℕ} (e upd hard k i : ℕ) (o : Op) (T : List ℕ)
    (space : ℝ) (c u : Config w) : Prop :=
  Result e upd hard o k i T [] (feed c o.words) u ∧ u.coinPos=c.coinPos ∧ LeReal (usedCells u) space

structure Handlers {w : ℕ} (R : Program) (η : ℕ→BitVec w) (I : ℕ → Config w → Prop)
    (e upd hard k i : ℕ) (o : Op) (T : List ℕ) (space budget : ℝ) (good : Prop) (c : Config w) : Prop where
  update : (∀κ pat,o≠.qry κ pat) → ∀ u,
    Handoff e upd hard k i o T space c u →
    RunHandler R η I i k T o space (budget-(overhead+4*charge k T.length o : ℝ)) good u
  query : ∀κ pat,o=.qry κ pat → directCount k T.length pat.length κ=none → ∀u,
    Handoff e upd hard k i o T space c u →
    RunHandler R η I i k T o space (budget-(overhead+4*charge k T.length o : ℝ)) good u
  direct : ∀κ pat count,o=.qry κ pat → directCount k T.length pat.length κ=some count → ∀u,
    Handoff e upd hard k i o T space c u →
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
end DynApproxIdx.Main.NativeAssembleCoinFixedScale



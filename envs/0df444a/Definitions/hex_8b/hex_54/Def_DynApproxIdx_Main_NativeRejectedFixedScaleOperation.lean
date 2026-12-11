-- Prove2me | Definitions.hex_8b.hex_54.Def_DynApproxIdx_Main_NativeRejectedFixedScaleOperation
-- name    : DynApproxIdx_Main_NativeRejectedFixedScaleOperation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:57:12.877477+00:00
-- url     : https://prove2.me/theorems/8b543116-f10b-5525-b6b3-ac36e82633fc
-- title:
--   Complete a rejected fixed-scale query through the ordinary dispatcher
-- statement:
--   The fixed-scale program reads the actual operation, runs the exact fallback selected by the stored flag, and completes at the next operation read with the required header and exact answer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_99.hex_ff.Def_DynApproxIdx_Main_NativeFixedScaleResidualHandler

namespace DynApproxIdx.Main.NativeRejectedFixedScaleOperation
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (Domain Header tag overhead)
open FixedScaleController (observe header)
open NativeRejectedHardQuery (Protected commitCell)

structure Input (σ w frame B top root inv a b tmp k count : ℕ) (tree : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T : List ℕ) (κ : QKind) (c : Config w) : Prop where
  domain : Domain σ w k T.length count (.qry κ P)
  residual : directCount k T.length P.length κ=none
  supplied : c.input=(Op.qry κ P).words
  current : Header c k T.length count
  width : NativeRejectedHardQuery.Width σ w frame
  keepHeader : Protected a b tmp P.length T.length header ∧ Protected a b tmp P.length T.length (header+3)
  fallback : ∀u : NatState,
    u.input=P → u.mem 0=P.length → u.mem 4=tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀i,128 ≤ i → u.mem i=(c.mem i).toNat) →
    NativeRejectedHardQuery.Input σ frame B top root inv a b tmp k count tree names P T κ u

def Spec : Prop :=
  ∀ (σ w probPower arenaPower frame B top root inv a b tmp k count : ℕ) (tree : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T : List ℕ) (κ : QKind)
    (updates fast : ℕ→Program) (η : ℕ→BitVec w) (c : Config w),
      let R:=NativeFixedScaleResidualHandler.program probPower arenaPower frame updates fast
      let e:=FixedScaleDispatch.startPc probPower arenaPower
      c.pc=e → Input σ w frame B top root inv a b tmp k count tree names P T κ c →
      ∃ (t : ℕ) (out : List ℕ),t≤overhead+4*P.length+NativeRejectedHardQuery.work frame tree k P T κ ∧
        AnswerOK k P T out κ ∧ let d:=run R η c t
        d.pc=e ∧ complete R η c=some d ∧ time R η c=(t : ℕ∞) ∧ d.input=[] ∧ d.output=c.output++out ∧
        Header d k T.length (count+1) ∧
        (∀j,Protected a b tmp P.length T.length j → j≠commitCell → d.mem j=c.mem j) ∧
        ∀j≤t,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+(overhead+NativeRejectedHardQuery.space frame tree P T : ℕ)
end DynApproxIdx.Main.NativeRejectedFixedScaleOperation



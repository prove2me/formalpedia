-- Prove2me | Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery
-- name    : DynApproxIdx_Main_NativeRejectedHardQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:54:37.275351+00:00
-- url     : https://prove2.me/theorems/3ba50a85-1118-501b-b0e2-df07d331aa7e
-- title:
--   Complete the rejected hard-query operation on the word RAM
-- statement:
--   The native path follows the physical rejection flag, returns an exact answer, and commits the operation. Only the reserved fallback arrays, scratch words and operation counter can change above the registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6f.hex_87.Def_DynApproxIdx_Main_NativeFallbackGate
import Definitions.hex_cd.hex_55.Def_DynApproxIdx_Main_NativeFallbackQueryHandler
import Definitions.hex_20.hex_fd.Def_DynApproxIdx_Main_NativeCommitFixedScaleOperation

namespace DynApproxIdx.Main.NativeRejectedHardQuery
open DynBrooks RangeTree.RAM
open FixedScaleController (header)
open NativeFallbackQueryHandler (ingressTime)
open NativeSnapshotFallback (snapshotTime)

def flagCell := header+12
def commitCell := NativeCommitFixedScaleOperation.cell
def gateTime := NativeFallbackGate.allowance flagCell
def commitTime := NativeCommitFixedScaleOperation.allowance
def work (frame : ℕ) (x : Option SignatureArena.Bin) (k : ℕ) (P T : List ℕ) (κ : QKind) :=
  gateTime+(ingressTime frame P.length+snapshotTime x T.length+
    (NativeRawSearch.program.emit.size+2)*NativeRawSearch.work P.length T.length k κ)+1+commitTime
def space (frame : ℕ) (x : Option SignatureArena.Bin) (P T : List ℕ) :=
  gateTime+(ingressTime frame P.length+snapshotTime x T.length+136)+commitTime

def Protected (a b tmp m n j : ℕ) :=
  128 ≤ j ∧ (j < a ∨ a+m≤j) ∧ (j < b ∨ b+n≤j) ∧ j∉NativeRawSearchSpace.workspace tmp

structure Input (σ frame B top root inv a b tmp k count : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  rejection : s.mem flagCell=1
  countAt : s.mem commitCell=count
  preserved : Protected a b tmp P.length T.length commitCell
  countFit : count+1<cap σ
  cellsFit : flagCell<cap σ ∧ commitCell<cap σ
  fallback : ∀u,u.input=s.input → (∀j,Outside 64 j → j≠7 → j≠8 → u.mem j=s.mem j) →
    NativeFallbackQueryHandler.Input (cap σ) frame B top root inv a b tmp k x names P T [] κ u

def Width (σ w frame : ℕ) :=
  0<w ∧ 8*((NativeFallbackGate.loadFlag flagCell).degree+1)*Nat.clog 2 (σ+3)≤w ∧
  8*((NativeFallbackQueryHandler.program frame).degree+1)*Nat.clog 2 (σ+3)≤w ∧
  8*(FixedScaleDispatch.increment.degree+1)*Nat.clog 2 (σ+3)≤w

structure Code (R : Program) (hard rejected commit next frame : ℕ) : Prop where
  gate : At R hard (NativeFallbackGate.code flagCell hard rejected)
  fallback : At R rejected ((NativeFallbackQueryHandler.program frame).emit.code rejected)
  return_ : R[rejected+(NativeFallbackQueryHandler.program frame).emit.size]?=some (.jmp commit)
  commit : At R commit (NativeCommitFixedScaleOperation.code commit next)
  next : R[next]?=some (.read 0)

def Spec : Prop :=
  ∀ (σ w frame B top root inv a b tmp k count : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T : List ℕ) (κ : QKind) (s : NatState), Input σ frame B top root inv a b tmp k count x names P T κ s →
    Width σ w frame →
    ∀ (R : Program) (η : ℕ→BitVec w) (hard rejected commit next : ℕ) (c : Config w),c.pc=hard →
      Code R hard rejected commit next frame → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ),t≤work frame x k P T κ ∧ AnswerOK k P T out κ ∧ let d:=run R η c t
        d.pc=next ∧ complete R η c=some d ∧ time R η c=(t : ℕ∞) ∧ d.input=[] ∧ d.output=c.output++out ∧
        (d.mem commitCell).toNat=count+1 ∧
        (∀j,Protected a b tmp P.length T.length j → j≠commitCell → d.mem j=c.mem j) ∧
        ∀j≤t,(run R η c j).coinPos=c.coinPos ∧ usedCells (run R η c j)≤usedCells c+(space frame x P T : ℕ)
end DynApproxIdx.Main.NativeRejectedHardQuery



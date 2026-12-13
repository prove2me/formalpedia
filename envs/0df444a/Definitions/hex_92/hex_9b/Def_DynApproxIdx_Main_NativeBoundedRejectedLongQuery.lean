-- Prove2me | Definitions.hex_92.hex_9b.Def_DynApproxIdx_Main_NativeBoundedRejectedLongQuery
-- name    : DynApproxIdx_Main_NativeBoundedRejectedLongQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:46:05.90181+00:00
-- url     : https://prove2.me/theorems/929b3c66-9f91-5302-95f1-9589eb414225
-- title:
--   Operation-level execution of oversized queries in fallback mode
-- statement:
--   At the rejected residual-query branch, an oversized pattern is drained from the input without copying it into the fallback heap. The physical machine returns the correct empty answer, advances the operation counter, preserves all protected cells, and satisfies the query-length time and per-step space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM construction; bounded streaming fallback query.

import Definitions.hex_d7.hex_61.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualHandler
import Definitions.hex_c7.hex_39.Def_DynApproxIdx_Main_NativeBoundedFallbackLongPhysicalBare
import Definitions.hex_20.hex_fd.Def_DynApproxIdx_Main_NativeCommitFixedScaleOperation

namespace DynApproxIdx.Main.NativeBoundedRejectedLongQuery
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input cutoff)
open NativeBoundedFallbackQueryRAM (fallbackTime)
open NativeBoundedFixedScaleResidualHandler (Code)
open NativeRejectedHardQuery (commitTime commitCell)

def program (frame : ℕ) := NativeBoundedFallbackQueryRAM.program frame
def work (frame : ℕ) (P T : List ℕ) (k : ℕ) (κ : QKind) :=
  ((program frame).emit.size+2)*(4*P.length+18+fallbackTime none P.length T.length k κ)+1+commitTime
def space (frame : ℕ) (P T : List ℕ) (k : ℕ) (κ : QKind) :=
  ((program frame).emit.size+2)*(4*P.length+18+fallbackTime none P.length T.length k κ)+137+commitTime

def Width (σ w frame : ℕ) :=
  0<w ∧ 8*((program frame).degree+1)*Nat.clog 2 (σ+3)≤w ∧
  8*(FixedScaleDispatch.increment.degree+1)*Nat.clog 2 (σ+3)≤w

structure Protected (a b tmp m n j : ℕ) : Prop where
  low : 128≤j
  apartA : j<a ∨ a+m≤j
  apartB : j<b ∨ b+n≤j
  apartTmp : j∉NativeRawSearchSpace.workspace tmp

structure Code (R : Program) (rejected commit next frame : ℕ) : Prop where
  query : At R rejected ((program frame).emit.code rejected)
  return_ : R[rejected+(program frame).emit.size]?=some (.jmp commit)
  commit : At R commit (NativeCommitFixedScaleOperation.code commit next)
  next : R[next]?=some (.read 0)

def Spec : Prop :=
  ∀ (σ w frame B top root inv a b tmp k count : ℕ) (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input (cap σ) frame a b tmp root inv k T.length κ P tail s → tail=[] →
    cutoff κ T.length k<P.length → s.mem NativeRejectedHardQuery.commitCell=count →
    NativeRejectedHardQuery.commitCell<cap σ → count+1<cap σ →
    Width σ w frame →
    ∀ (R : Program) (η : ℕ→BitVec w) (rejected commit next : ℕ) (c : Config w),c.pc=rejected →
      Code R rejected commit next frame → Matches s (view c) →
      ∃ (t : ℕ) (out : List ℕ),t≤work frame P T k κ ∧ AnswerOK k P T out κ ∧
        let d:=run R η c t
        d.pc=next ∧ complete R η c=some d ∧ time R η c=(t : ℕ∞) ∧ d.input=[] ∧
        d.output=c.output++out ∧ (d.mem NativeRejectedHardQuery.commitCell).toNat=count+1 ∧
        (∀j,Protected a b tmp P.length T.length j → j≠NativeRejectedHardQuery.commitCell → d.mem j=c.mem j) ∧
        ∀j≤t,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+(space frame P T k κ : ℕ)
end DynApproxIdx.Main.NativeBoundedRejectedLongQuery



-- Prove2me | Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader
-- name    : DynApproxIdx_Main_NativeAdvanceEditPatchHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:26:35.287421+00:00
-- url     : https://prove2.me/theorems/ca4edd8b-9fc5-5cd7-ab38-98b59f35cf77
-- title:
--   Publish the next edit control and alternate descriptor banks
-- statement:
--   The next row uses the saved parent rank, the exact old and new counts and the new descriptor pointer. The two physical output banks alternate with the row ordinal, separating each produced slab from its neighbor and from the preceding generation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_d4.hex_33.Def_DynApproxIdx_Main_NativeRelayLoadedPatch

namespace DynApproxIdx.Main.NativeAdvanceEditPatchHeader
open DynBrooks RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad

def patchBase : ℕ := 159

def bankBase (base U phase : ℕ) := base+2*U*(phase%2)
def oldEnd (base U phase : ℕ) := bankBase base U phase+U
def newEnd (base U phase : ℕ) := bankBase base U phase+2*U

def bankExpr : Expr := loadWord patchBase+2*loadWord (header+7)*(loadWord passCell%2)
def selectBank := Cmd.seq (.store (.lit (limitField .old)) (bankExpr+loadWord (header+7)))
  (.store (.lit (limitField .new)) (bankExpr+2*loadWord (header+7)))

def move (dst src : ℕ) := Cmd.store (.lit dst) (loadWord src)
def advance := Cmd.seq (move cutCell savedOrigin) (.seq (move removeCell (startField .old+1))
  (.seq (move arrayCell (startField .new)) (move lengthCell (startField .new+1))))

def Spec :=
  (∀ (R rank removed start added : ℕ) (s : NatState),159 < R → rank < R → removed < R → start < R → added < R →
    s.mem savedOrigin=rank → s.mem (startField .old+1)=removed → s.mem (startField .new)=start → s.mem (startField .new+1)=added →
    ∃ d,BEval R advance s 4 d ∧ d.mem cutCell=rank ∧ d.mem removeCell=removed ∧ d.mem arrayCell=start ∧ d.mem lengthCell=added ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → d.mem i=s.mem i) ∧
  (∀ (R base U phase : ℕ) (s : NatState),159 < R → base < R → U < R → phase < R →
    s.mem patchBase=base → s.mem (header+7)=U → s.mem passCell=phase →
    ∃ d,BEval R selectBank s 2 d ∧ d.mem (limitField .old)=oldEnd base U phase ∧ d.mem (limitField .new)=newEnd base U phase ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i≠limitField .old → i≠limitField .new → d.mem i=s.mem i) ∧
  advance.room ∧ selectBank.room ∧
  (∀ (base U phase left right nextL nextR n m n' m' : ℕ),
    left+6*n=oldEnd base U phase → right+6*m=newEnd base U phase →
    nextL+6*n'=oldEnd base U (phase+1) → nextR+6*m'=newEnd base U (phase+1) →
    6*n ≤ U → 6*m ≤ U → 6*n' ≤ U → 6*m' ≤ U →
    oldEnd base U phase ≤ right ∧ oldEnd base U (phase+1) ≤ nextR ∧
    (newEnd base U phase ≤ nextL ∨ newEnd base U (phase+1) ≤ left))
end DynApproxIdx.Main.NativeAdvanceEditPatchHeader



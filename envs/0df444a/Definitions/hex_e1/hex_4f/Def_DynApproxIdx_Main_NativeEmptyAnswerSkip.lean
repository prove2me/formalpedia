-- Prove2me | Definitions.hex_e1.hex_4f.Def_DynApproxIdx_Main_NativeEmptyAnswerSkip
-- name    : DynApproxIdx_Main_NativeEmptyAnswerSkip
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T17:14:12.287595+00:00
-- url     : https://prove2.me/theorems/e14f2b3b-c560-566f-90d2-c8c22be7290a
-- title:
--   Skip snapshot search for a provably oversized pattern
-- statement:
--   If the pattern exceeds the text length for a Hamming query, or the text length plus the edit budget for an edit query, there are no occurrences. With the oversized flag set, the program takes the skip branch of the snapshot fallback and adds no output. This proves an empty answer without requiring decoded search arguments or a pattern buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 query length cutoff; empty occurrence bounds.

import Definitions.hex_29.hex_3d.Def_DynApproxIdx_Main_NativeSnapshotFallback

namespace DynApproxIdx.Main.NativeEmptyAnswerSkip
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def cutoff (κ : QKind) (n k : ℕ) := if ShortWindow.canEdit κ then n+k else n
def program := Cmd.ifLt 0 (reg 58) .skip NativeSnapshotFallback.program

structure Input (R n k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState) : Prop where
  registers : 64<R ∧ n=T.length ∧ k<R
  oversized : s.mem 58=1
  long : cutoff κ n k<P.length

def Spec : Prop :=
  (∀ (R n k : ℕ) (P T : List ℕ) (κ : QKind) (s : NatState), Input R n k P T κ s →
    ∃d,BEval R program s 1 d ∧ AnswerOK k P T [] κ ∧ d=s) ∧ program.room
end DynApproxIdx.Main.NativeEmptyAnswerSkip



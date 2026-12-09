-- Prove2me | Definitions.hex_6e.hex_b8.Def_DynApproxIdx_Main_SnapshotMergeRAM
-- name    : DynApproxIdx_Main_SnapshotMergeRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:48:52.705276+00:00
-- url     : https://prove2.me/theorems/6eb83cfd-37ee-5cbc-93fd-b6eb688b9210
-- title:
--   A native word-RAM decision for partially consumed snapshot scan records
-- statement:
--   A merge decision consumes the left or right head, carries a possible residual count and emits zero or one scan record. Its finite assembly image uses four compact tag values, signed comparisons on counts and full-width literal words. The return labels tell the caller which input pointer to advance.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical snapshot reconstruction for a rebuilding phase.

import Definitions.hex_6e.hex_55.Def_DynApproxIdx_Main_SnapshotMerge
import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run

namespace DynApproxIdx.Main
open DynBrooks

/-- Pop one front record, keep a possibly shortened record in the other
input register pair, and optionally append one record to the output. -/
inductive ScanDecision where
  | done
  | takeLeft (right : TextScan) (emitted : Option TextScan)
  | takeRight (left emitted : Option TextScan)
  deriving DecidableEq

def TextScan.decideNext : Option TextScan → Option TextScan → ScanDecision
  | _,none => .done
  | f,some (.emit x) => .takeRight f (some (.emit x))
  | none,some (.use _ _) => .takeRight none none
  | some (.use false n),some (.use b m) => .takeLeft (.use b m) (some (.use false n))
  | some (.emit x),some (.use b m) =>
    if m=0 then .takeRight (some (.emit x)) none
    else .takeLeft (.use b (m-1)) (if b then some (.emit x) else none)
  | some (.use true n),some (.use b m) =>
    if n ≤ m then .takeLeft (.use b (m-n)) (some (.use b n))
    else .takeRight (some (.use true (n-m))) (some (.use b m))

/-- The arithmetic kernel of two sorted scan streams. Registers 4–5 and 6–7
hold the left and right record. Registers 8–9 hold the optional output record.
Tags are zero for exhaustion, one for deletion, two for copying and three for
a literal. Literal words never pass through a signed comparison. -/
def scanMergeCode (entry nextLeft nextRight done : ℕ) : Program :=
  [.sub 10 6 1,.bltz 10 done,.sub 10 6 3,.bltz 10 (entry+7),
   .add 8 3 0,.add 9 7 0,.jmp nextRight,
   .sub 10 4 1,.bltz 10 (entry+21),.sub 10 4 2,.bltz 10 (entry+25),
   .sub 10 4 3,.bltz 10 (entry+28),.sub 10 7 1,.bltz 10 (entry+21),
   .sub 7 7 1,.sub 10 6 2,.bltz 10 (entry+23),
   .add 8 3 0,.add 9 5 0,.jmp nextLeft,
   .add 8 0 0,.jmp nextRight,.add 8 0 0,.jmp nextLeft,
   .add 8 1 0,.add 9 5 0,.jmp nextLeft,
   .sub 10 7 5,.bltz 10 (entry+34),.sub 7 7 5,.add 8 6 0,.add 9 5 0,.jmp nextLeft,
   .sub 5 5 7,.add 8 6 0,.add 9 7 0,.jmp nextRight]

def scanTag : Option TextScan → ℕ
  | none => 0 | some (.use false _) => 1 | some (.use true _) => 2 | some (.emit _) => 3

def ScanHeadWords {w : ℕ} (c : Config w) (i : ℕ) (h : Option TextScan) : Prop :=
  c.mem i=BitVec.ofNat w (scanTag h) ∧
  match h with | none => True | some (.use _ n) | some (.emit n) => c.mem (i+1)=BitVec.ofNat w n

def ScanCountFits (w : ℕ) : Option TextScan → Prop
  | some (.use _ n) => n < 2^(w-1) | _ => True

def ScanDecisionReturn {w : ℕ} (c : Config w) (l r done : ℕ) : ScanDecision → Prop
  | .done => c.pc=done
  | .takeLeft head x => c.pc=l ∧ ScanHeadWords c 6 (some head) ∧ ScanHeadWords c 8 x
  | .takeRight head x => c.pc=r ∧ ScanHeadWords c 4 head ∧ ScanHeadWords c 8 x

def ScanDecisionEquation (f g : List TextScan) : Prop :=
  match TextScan.decideNext f.head? g.head? with
  | .done => TextScan.countedMerge f g=(0,[])
  | .takeLeft r out =>
    let t:=TextScan.countedMerge f.tail (r::g.tail)
    TextScan.countedMerge f g=(t.1+1,out.toList++t.2)
  | .takeRight l out =>
    let t:=TextScan.countedMerge (l.toList++f.tail) g.tail
    TextScan.countedMerge f g=(t.1+1,out.toList++t.2)

def SnapshotMergeRAMSpec : Prop :=
  (∀ f g, ScanDecisionEquation f g) ∧
  ∀ (P : Program) (entry nextLeft nextRight done : ℕ),
    (∀ i < 38, P[entry+i]?=(scanMergeCode entry nextLeft nextRight done)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : Config w) (f g : Option TextScan),
    c.pc=entry → c.mem 0=0 → c.mem 1=1 → c.mem 2=BitVec.ofNat w 2 → c.mem 3=BitVec.ofNat w 3 →
    3 < 2^(w-1) → ScanCountFits w f → ScanCountFits w g → ScanHeadWords c 4 f → ScanHeadWords c 6 g →
    ∃ t, 1 ≤ t ∧ t ≤ 20 ∧ ScanDecisionReturn (run P η c t) nextLeft nextRight done (TextScan.decideNext f g) ∧
      ∀ a ≤ t, let d:=run P η c a;
        d.input=c.input ∧ d.output=c.output ∧ d.coinPos=c.coinPos ∧
        (∀ i, i ∉ ({5,7,8,9,10} : Finset ℕ) → d.mem i=c.mem i) ∧ usedCells d ≤ usedCells c+5

end DynApproxIdx.Main



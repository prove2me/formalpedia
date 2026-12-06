-- Prove2me | Definitions.hex_32.hex_36.Def_SscTourNative
-- name    : SscTourNative
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:17.110012+00:00
-- url     : https://prove2.me/theorems/32369ecd-030f-54a0-b7ae-e87176d92d75
-- title:
--   Serializing the tour network
-- statement:
--   Emit the contraction instance on tape and decode its answer for each prescribed quota vector.

import Definitions.hex_b4.hex_cd.Def_SscTourQuota
import Definitions.hex_9f.hex_40.Def_SscTourGate
import Definitions.hex_0f.hex_96.Def_SscCoverNative
import Definitions.hex_b7.hex_bf.Def_SscWordQuery

set_option maxHeartbeats 1200000

namespace Ssc.TourNative

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverQueryTask CoverTests
open TourFields TourQuota TourGate

def changeGuess (k w : List Bool) := key (n k) (height k) (z k) (data k) w
def scale (k : List Bool) := GridScale.scale (n k) (z k) (wire k)
def chosen (k : List Bool) := if valid k then network k (scale k) else CoverNative.dummy
def word (k : List Bool) := GridExternal.encode (scale k) (z k) (wire k) (desc false k) (desc true k)
def image (k : List Bool) := if valid k then word k else NativeStack.bodyBits (D1.encode CoverNative.dummy)
def success (k : List Bool) := valid k && decide (0<PredicateNetwork.count gate (chosen k))
def bits (ctx : List Bool) := guessWidth (n ctx) (height ctx) (z ctx)
def before (s : State) := threeWords (rawWords (s 0) (s 1) (s 2)) (image (changeGuess (s 0) (s 1))) []
def after (s : State) :=
  let saved := s 0
  let ctx := entry saved 0
  let w := entry saved 1
  threeWords ctx w [BinaryMagnitude.top (entry saved 2) || (valid (changeGuess ctx w) && decide (0<bitsValue (s 1)))]
def result (ctx : List Bool) := QuantifiedScan.seen (fun w=>success (changeGuess ctx w)) (bits ctx) false (2^bits ctx)

variable {b : ℕ} {k w : Store b→List Bool} {i : Store b→ℕ}
def changeCode (K : Routine k) (W : Routine w) : Routine (fun s=>changeGuess (k s) (w s)) :=
  triple (nCode K) (hCode K) (triple (zCode K) (dataCode K) W)
noncomputable def descCode (rhs : Bool) : GridExternal.DescCode (desc rhs) := fun K G=>triple (literal [rhs]) G K
noncomputable def wordCode (alu : BinaryMagnitude.Sound) (K : Routine k) : Routine (fun s=>word (k s)) :=
  GridExternal.writer (@wireCode alu) (descCode false) (descCode true) K (zCode K)
    (GridScale.code (@wireCode alu) K (nCode K) (zCode K))
noncomputable def imageCode (alu : BinaryMagnitude.Sound) (K : Routine k) : Routine (fun s=>image (k s)) :=
  whenTrue (validCode K) (wordCode alu K) (literal (NativeStack.bodyBits (D1.encode CoverNative.dummy)))
def bitsCode : Number (fun s : State=>bits (s 0)) :=
  let k := argument (0:Fin 3)
  TourQuota.widthCode (nCode k) (hCode k) (zCode k)
noncomputable def inCode (alu : BinaryMagnitude.Sound) : Columns before :=
  arguments (triple (argument 0) (argument 1) (argument 2)) (imageCode alu (changeCode (argument 0) (argument 1))) (literal [])
noncomputable def outCode (alu : BinaryMagnitude.Sound) : Columns after := by
  let saved := argument (0:Fin 3)
  let ctx := arg saved 0
  let w := arg saved 1
  let k := changeCode ctx w
  let positive := (neg (BinaryMagnitude.atMost alu (argument (1:Fin 3)) (literal []))).convert (g:=fun s=>[decide (0<bitsValue (s 1))]) (fun s=>by
    change [!decide (bitsValue (s 1)≤0)]=[decide (0<bitsValue (s 1))]
    by_cases h : bitsValue (s 1)=0 <;> simp [h,Nat.pos_iff_ne_zero])
  exact arguments ctx w (disj (BinaryMagnitude.front (arg saved 2)) (conj (validCode k) positive))

theorem eligible (k : List Bool) : Admissible 2 2 (chosen k) ∧ (chosen k).ell=1 ∧ (chosen k).prec=(chosen k).edges+1 := by
  unfold chosen;split
  · exact ⟨GridScale.eligible _ _ _ _ _,rfl,rfl⟩
  · exact ⟨GridScale.eligible _ _ _ _ _,rfl,rfl⟩
theorem encodes (k : List Bool) : word k=NativeStack.bodyBits (D1.encode (network k (scale k))) :=
  (GridExternal.exactInput (scale k) (z k) (wire k) (desc false k) (desc true k)).symm
attribute [local irreducible] word network scale valid

theorem setup (ctx w : List Bool) (a : Bool) : before (threeWords ctx w [a])=
    threeWords (rawWords ctx w [a]) (NativeStack.bodyBits (D1.encode (chosen (changeGuess ctx w)))) [] := by
  change threeWords (rawWords ctx w [a]) (image (changeGuess ctx w)) []=_
  by_cases ok : valid (changeGuess ctx w)=true
  · simp only [image,chosen,ok,ite_true,encodes]
  · simp only [image,chosen,ok,Bool.false_eq_true,if_false]
theorem done_ (ctx w : List Bool) (a : Bool) :
    let k := changeGuess ctx w
    let I := chosen k
    after (threeWords (rawWords ctx w [a]) (PascalTape.digit I.prec (PredicateNetwork.count gate I)) [])=
      threeWords ctx w [a || success k] := by
  intro k I
  have eq := PredicateNetwork.recovery gate I (eligible k).2.2
  simp only [after,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,atZero,atOne,atTwo,eq,success]
  rfl

@[simp] theorem changeKey (n h z : ℕ) (data old w : List Bool) :
    changeGuess (key n h z data old) w=key n h z data w := by simp [changeGuess]

end Ssc.TourNative



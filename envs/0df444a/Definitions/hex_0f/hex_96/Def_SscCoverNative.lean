-- Prove2me | Definitions.hex_0f.hex_96.Def_SscCoverNative
-- name    : SscCoverNative
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:53.132661+00:00
-- url     : https://prove2.me/theorems/0f9698ee-661f-5b49-80e3-cbe1f9a254ca
-- title:
--   Calling the contraction machine on a guess
-- statement:
--   Prepare the encoded network, evaluate its count, and update the current optimum.

import Definitions.hex_c7.hex_35.Def_SscCoverScore
import Definitions.hex_1f.hex_da.Def_SscNetworkCall

namespace Ssc.CoverNative

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverQueryTask CoverTests

def env {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z : ℕ) := rawWords (context sets) (natWord z) []
def guessKey (env_ w : List Bool) :=
  let ctx := entry env_ 0
  rawWords ctx (entry env_ 1) (CoverGuess.table (entry ctx 0).length (entry env_ 1).length w)

def dummy : D1.Input := GridPorts.input (GridScale.scale 0 0 (fun _ _=>0)) 0 (fun _ _=>0) (fun _=>[]) (fun _=>[])
def image (k : List Bool) := if CoverValidity.valid k then CoverBuild.word k (CoverValidity.networkScale k)
  else NativeStack.bodyBits (D1.encode dummy)
def before (s : State) := threeWords (rawWords (s 0) (s 1) (s 2)) (image (guessKey (s 0) (s 1))) []
def after (s : State) :=
  let saved := s 0
  let ctx := entry saved 0
  let w := entry saved 1
  let acc := entry saved 2
  let k := guessKey ctx w
  let better := CoverValidity.valid k && decide (0<bitsValue (s 1))
  threeWords ctx w (if better then natWord (min acc.length (CoverScore.amount k)) else acc)

variable {b : ℕ} {e w k : Store b→List Bool}
noncomputable def keyCode (E : Routine e) (W : Routine w) : Routine (fun x=>guessKey (e x) (w x)) :=
  let ctx := arg E 0
  triple ctx (arg E 1) (CoverGuess.tableCode (size (arg ctx 0)) (size (arg E 1)) W)
noncomputable def imageCode (alu : BinaryMagnitude.Sound) (K : Routine k) : Routine (fun x=>image (k x)) :=
  whenTrue (CoverValidity.checker K) (CoverBuild.code alu K (CoverValidity.scaleCode alu K)) (literal (NativeStack.bodyBits (D1.encode dummy)))
noncomputable def inCode (alu : BinaryMagnitude.Sound) : Columns before :=
  arguments (triple (argument 0) (argument 1) (argument 2)) (imageCode alu (keyCode (argument 0) (argument 1))) (literal [])

noncomputable def outCode (alu : BinaryMagnitude.Sound) : Columns after := by
  let saved := argument (0:Fin 3)
  let ctx := arg saved 0
  let w := arg saved 1
  let acc := arg saved 2
  let k := keyCode ctx w
  let positive := (neg (BinaryMagnitude.atMost alu (argument (1:Fin 3)) (literal []))).convert (g:=fun s=>[decide (0<bitsValue (s 1))]) (fun s=>by
    change [!decide (bitsValue (s 1)≤0)]=[decide (0<bitsValue (s 1))]
    by_cases h : bitsValue (s 1)=0 <;> simp [h,Nat.pos_iff_ne_zero])
  exact arguments ctx w (whenTrue (conj (CoverValidity.checker k) positive) (smaller (size acc) (CoverScore.amountCode k)) acc)

def chosenInput {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) :=
  if CoverValidity.valid (CoverScore.key sets z w) then CoverScore.input sets hz w else dummy

noncomputable def update {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) (a : ℕ) :=
  if CoverValidity.valid (CoverScore.key sets z w) && decide (0<PredicateNetwork.count CoverGate.gate (CoverScore.input sets hz w)) then
    min a (CoverScore.amount (CoverScore.key sets z w)) else a

theorem proofInput {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) :
    let I := chosenInput sets hz w
    D1.Admissible 2 2 I ∧ I.ell=1 ∧ I.prec=I.edges+1 := by
  dsimp only [chosenInput]
  split
  · let g := CoverGuess.table n z w
    let key := CoverBuild.key sets z g
    let D := CoverBuild.data sets hz g
    have eq : CoverValidity.networkScale key=GridScale.scale n z (CoverGrid.width D) := by
      rw [CoverValidity.networkScale,CoverBuild.nkey,CoverBuild.zkey,CoverBuild.widths sets hz g]
    refine ⟨?_,rfl,rfl⟩
    change D1.Admissible 2 2 (CoverGrid.network D (CoverValidity.networkScale key))
    rw [eq]
    exact GridScale.eligible n z _ _ _
  · exact ⟨GridScale.eligible 0 0 _ _ _,rfl,rfl⟩

theorem atKey {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (w : List Bool) :
    guessKey (env sets z) w=CoverScore.key sets z w := by
  simp only [guessKey,env,context,atZero,atOne,lengthNat,CoverScore.key,CoverBuild.key]

theorem setup {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) (a : ℕ) :
    before (threeWords (env sets z) w (natWord a))=threeWords (rawWords (env sets z) w (natWord a))
      (NativeStack.bodyBits (D1.encode (chosenInput sets hz w))) [] := by
  simp only [before,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,atKey,image,chosenInput]
  split
  · exact congrArg (fun out=>threeWords (rawWords (env sets z) w (natWord a)) out []) (CoverBuild.built sets hz (CoverGuess.table n z w) _)
  · rfl

theorem done_ {n m z : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z) (w : List Bool) (a : ℕ) :
    let I := chosenInput sets hz w
    after (threeWords (rawWords (env sets z) w (natWord a)) (PascalTape.digit I.prec (PredicateNetwork.count CoverGate.gate I)) [])=
      threeWords (env sets z) w (natWord (update sets hz w a)) := by
  intro I
  have exact_ := PredicateNetwork.recovery CoverGate.gate I (proofInput sets hz w).2.2
  simp only [after,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,atZero,atOne,atTwo,atKey,lengthNat,exact_,update]
  cases h : CoverValidity.valid (CoverScore.key sets z w)
  · simp [h]
  · have eq : I=CoverScore.input sets hz w := by simp [I,chosenInput,h]
    rw [eq]
    by_cases positive : 0<PredicateNetwork.count CoverGate.gate (CoverScore.input sets hz w) <;> simp [h,positive]

end Ssc.CoverNative



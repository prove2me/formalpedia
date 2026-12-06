-- Prove2me | Definitions.hex_3f.hex_08.Def_SscWordRequest
-- name    : SscWordRequest
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:44.136191+00:00
-- url     : https://prove2.me/theorems/3f080ece-06f6-5cba-8ca4-782a93f11243
-- title:
--   A single-tape encoding for two word arguments
-- statement:
--   Decode two framed bit words at entry and return the output at the final head position.

import Definitions.hex_7a.hex_63.Def_SscMatrixTape
import Definitions.hex_7b.hex_cf.Def_SscDirectoryBudget
import Definitions.hex_5b.hex_32.Def_SscTapeLoops

namespace Ssc.WordRequest

open D1 WordCode WordFunction WordRecords SetMask Resources TapeTask

def decode (raw : List Bool) := make (raw.length/2) (fun j=>atBit raw (j*2))
def encode (ctx x : List Bool) := (framed ctx x).map bit

noncomputable def decoder {b : ℕ} {x : Store b→List Bool} (X : Routine x) : Routine (fun s=>decode (x s)) := by
  let i := times (headIndex b) (constant 2)
  apply (tab (get (lift X) i) (quotient (size X) (constant 2))).convert
  intro s; simp only [decode,Fin.tail_cons,Fin.cons_zero,lengthNat]

theorem decoded (xs : List Bool) : decode ((xs.map bit).flatMap symbolBits)=xs := by
  rw [decode,show ((xs.map bit).flatMap symbolBits).length=2*xs.length from OriginalRows.bitsLength xs,
    Nat.mul_div_cancel_left _ (by decide : 0<2)]
  apply List.ext_getElem
  · simp [make]
  · intro i left right
    simp only [make,List.getElem_map,List.getElem_range]
    rw [List.flatMap_map]
    have lookup := MatrixTape.fieldAt xs (fun b=>symbolBits (bit b)) 2 MatrixTape.bitSize i 0 right (by decide)
    simpa only [Nat.add_zero,MatrixTape.bitHead] using lookup

def startState (s : State) := threeWords (start (decode (s 0))) (rest (decode (s 0))) []
def endState (s : State) := threeWords (s 1) [] []

noncomputable def startCode : ∀i,Routine (fun s=>startState s i) :=
  let raw := decoder (argument (0:Fin 3))
  arguments (firstWord raw) (tailWords raw) (literal [])
def endCode : ∀i,Routine (fun s=>endState s i) := arguments (argument 1) (literal []) (literal [])
noncomputable def wrap (P : TapeTask.Program) := TapeTask.sequence (transform startCode) (TapeTask.sequence P (transform endCode))

theorem begin_ (ctx x : List Bool) : startState (threeWords ((encode ctx x).flatMap symbolBits) [] [])=threeWords ctx x [] := by
  simp only [startState,encode,threeWords,Matrix.cons_val_zero,decoded,(split ..).1,(split ..).2]

theorem wordBound (ctx x : List Bool) : (encode ctx x).length=2*ctx.length+1+x.length := by
  simp only [encode,List.length_map,DirectoryBudget.frameLength]

theorem clean (ctx x : List Bool) : Symbol.blank∉encode ctx x := by
  intro h; obtain ⟨b,_,hit⟩ := List.mem_map.mp h; cases b <;> contradiction

theorem physical (P : TapeTask.Program) (d : ℕ) : ∃e,∀ {B W : ℕ} (ctx x ans : List Bool),2≤B →
    (encode ctx x).length≤B → ans.length≤B →
    Executes P d B (2^W) (threeWords ctx x []) (threeWords ctx ans []) →
    Executes (wrap P) e B (2^W) (threeWords ((encode ctx x).flatMap symbolBits) [] []) (threeWords ans [] []) := by
  obtain ⟨a,prep⟩ := transformRun startCode
  obtain ⟨b,finish⟩ := transformRun endCode
  obtain ⟨c,tail⟩ := sequenceRun P (transform endCode) d b
  obtain ⟨e,seq⟩ := sequenceRun (transform startCode) (TapeTask.sequence P (transform endCode)) a c
  refine ⟨2*(e+2),?_⟩
  intro B W ctx x ans big size output run
  have pow : B≤B^2 := by simpa using Nat.pow_le_pow_right (show 1≤B by omega) (by decide : 1≤2)
  have twice : 2*B≤B^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ big
  have raw : (((encode ctx x).flatMap symbolBits)).length=2*(encode ctx x).length := by
    change (( (framed ctx x).map bit).flatMap symbolBits).length=_
    simpa only [encode,OriginalRows.bits,List.length_map] using OriginalRows.bitsLength (framed ctx x)
  rw [wordBound] at size
  have fits (y : List Bool) (ok : y.length≤B) : Fits (threeWords ctx y []) (B^2) :=
    RecursiveDriver.fit3 (by omega) (ok.trans pow) (Nat.zero_le _)
  have initialFit : Fits (threeWords ((encode ctx x).flatMap symbolBits) [] []) (B^2) :=
    RecursiveDriver.fit3 (by rw [raw,wordBound]; omega) (Nat.zero_le _) (Nat.zero_le _)
  have B2 : 2≤B^2 := big.trans pow
  have a1 := prep (B^2) _ B2 initialFit
  rw [begin_] at a1
  have a2 := finish (B^2) _ B2 (fits ans output)
  have a3 : Executes P d (B^2) (2^W) (threeWords ctx x []) (threeWords ctx ans []) := by
    obtain ⟨u,paid,tr⟩ := run
    have grow := Nat.pow_le_pow_left pow d
    exact ⟨u,paid.trans (Nat.mul_le_mul_right _ grow),StackCode.Workflow.widen _ tr grow⟩
  have all_ := seq B2 initialFit (fits x (by omega)) a1 (tail B2 (fits x (by omega)) (fits ans output) a3 a2)
  apply rescale (e:=2)
  apply charge all_ (by omega)
  have four : 4≤(B^2)^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left B2 _)
  have scale := Nat.mul_le_mul_right (2^W) four
  have := Nat.two_pow_pos W
  omega

end Ssc.WordRequest



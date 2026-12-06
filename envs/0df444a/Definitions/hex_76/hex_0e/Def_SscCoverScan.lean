-- Prove2me | Definitions.hex_76.hex_0e.Def_SscCoverScan
-- name    : SscCoverScan
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:35:39.795497+00:00
-- url     : https://prove2.me/theorems/760eb11c-0055-5b2b-8631-1ef58487245c
-- title:
--   Machine that visits the guessed local counts
-- statement:
--   Enumerate the fixed-width guesses and pass each one to a costed callback.

import Definitions.hex_9b.hex_d0.Def_SscCoverMinimum

namespace Ssc.CoverScan

open D1 WordCode WordFunction WordRecords Resources TapeTask CoverQueryTask

def bits (ctx : List Bool) := CoverGuess.width (entry (entry ctx 0) 0).length (entry ctx 1).length
def first (s : State) := threeWords (s 0) (framed (zeros (bits (s 0))) (s 2)) []
def last (s : State) := threeWords (s 0) [] (rest (s 1))

noncomputable def firstCode : Columns first :=
  let e := argument (0:Fin 3)
  let w := CoverGuess.widthCode (size (arg (arg e 0) 0)) (size (arg e 1))
  arguments e (framedWord (BinaryMagnitude.pad (literal []) w) (argument 2)) (literal [])
def lastCode : Columns last := arguments (argument 0) (literal []) (tailWords (argument 1))

noncomputable def program (P : Program) := sequence (transform firstCode) (sequence (loop (MaskFold.body P)) (transform lastCode))

theorem beginScan {n m : ℕ} (sets : Fin m→Finset (Fin n)) (z a : ℕ) :
    first (threeWords (CoverNative.env sets z) [] (natWord a))=
      AssignmentTask.state (CoverNative.env sets z) (CoverGuess.width n z) 0 (natWord a) [] := by
  simp only [first,threeWords,Matrix.cons_val_zero,Matrix.cons_val_two,bits,CoverNative.env,context,atZero,atOne,lengthNat,zeroCursor,AssignmentTask.state]
  rfl

theorem endScan (ctx : List Bool) (w j a : ℕ) :
    last (AssignmentTask.state ctx w j (natWord a) [])=threeWords ctx [] (natWord a) := by
  simp only [last,AssignmentTask.state,threeWords,Matrix.cons_val_zero,Matrix.cons_val_one,(split ..).2]

theorem run (P : Program) (d : ℕ) : ∃e,∀{n m z B a fee : ℕ} (sets : Fin m→Finset (Fin n)) (hz : 0<z),
    2≤B → (CoverNative.env sets z).length≤B → CoverGuess.width n z≤B → a≤B → 0<fee →
    (∀j<2^CoverGuess.width n z,let w := CoverMinimum.cursor n z j
      let x := CoverMinimum.seen sets hz a j
      Executes P d B fee (threeWords (CoverNative.env sets z) w (natWord x))
        (threeWords (CoverNative.env sets z) w (natWord (CoverNative.update sets hz w x)))) →
    Executes (program P) e B (2^CoverGuess.width n z*fee)
      (threeWords (CoverNative.env sets z) [] (natWord a))
      (threeWords (CoverNative.env sets z) [] (natWord (CoverMinimum.seen sets hz a (2^CoverGuess.width n z)))) := by
  obtain ⟨t,scan⟩ := MaskFold.run P d
  obtain ⟨h,enter⟩ := transformRun firstCode
  obtain ⟨k,leave⟩ := transformRun lastCode
  obtain ⟨w,second⟩ := sequenceRun (loop (MaskFold.body P)) (transform lastCode) t k
  obtain ⟨e,join⟩ := sequenceRun (transform firstCode) (sequence (loop (MaskFold.body P)) (transform lastCode)) h w
  refine ⟨4*(e+2),?_⟩
  intro n m z B a fee sets hz big space hw ha pos callback
  let W := CoverGuess.width n z
  let ctx := CoverNative.env sets z
  let acc (j : ℕ) := natWord (CoverMinimum.seen sets hz a j)
  let H := B^4
  have room : 3*B+1≤H := by
    have h_ : 8≤B^3 := (by decide : 8≤2^3).trans (Nat.pow_le_pow_left big 3)
    have mul := Nat.mul_le_mul_right B h_
    change _≤B^4; rw [pow_succ]; omega
  have wide : B≤H := by omega
  have high := big.trans wide
  have accRoom (j : ℕ) : (acc j).length≤B := by
    change (natWord _).length≤B; rw [lengthNat]; exact (CoverMinimum.bounded sets hz a j).trans ha
  have framesFit (j : ℕ) : Fits (AssignmentTask.state ctx W j (acc j) []) H := by
    apply RecursiveDriver.fit3 (space.trans wide) _ (Nat.zero_le _)
    rw [DirectoryBudget.frameLength,AssignmentTask.cursor,ChunkChoice.width]
    have h_ := accRoom j; change 2*W+1+(acc j).length≤H; change W≤B at hw; omega
  let start := threeWords ctx [] (natWord a)
  have sf : Fits start H := RecursiveDriver.fit3 (space.trans wide) (Nat.zero_le _) (by rw [lengthNat];omega)
  have begin_ := enter H start high sf
  rw [show first start=AssignmentTask.state ctx W 0 (acc 0) [] from beginScan sets z a] at begin_
  have repeat_ := scan ctx acc high pos (space.trans wide) (fun j _=>by have h_ := accRoom j; change W≤B at hw;omega)
    (fun j hj=>liftBase (callback j hj) wide)
  have close := leave H _ high (framesFit (2^W))
  have end_ := endScan ctx W (2^W) (CoverMinimum.seen sets hz a (2^W))
  change last (AssignmentTask.state ctx W (2^W) (acc (2^W)) [])=_ at end_
  rw [end_] at close
  have all_ := join high sf (framesFit 0) begin_ (second high (framesFit 0) (framesFit _) repeat_ close)
  apply rescale
  apply charge all_ (by omega)
  have base : 4≤H^2 := (by decide : 4≤2^2).trans (Nat.pow_le_pow_left high 2)
  have paid := Nat.mul_le_mul_right (2^W*fee) base
  have budget := Nat.mul_pos (Nat.two_pow_pos W) pos
  change 1+(2^W*fee+1)≤H^2*(2^W*fee)
  omega

end Ssc.CoverScan



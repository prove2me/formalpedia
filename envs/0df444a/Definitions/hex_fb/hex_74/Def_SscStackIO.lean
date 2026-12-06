-- Prove2me | Definitions.hex_fb.hex_74.Def_SscStackIO
-- name    : SscStackIO
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:42.192332+00:00
-- url     : https://prove2.me/theorems/fb748834-890a-564b-a898-b58c1dbdf496
-- title:
--   Raw input and output convention for compiled programs
-- statement:
--   A fixed initialization phase converts each nonblank input symbol to two bits and appends the delimiters for the specified number of stacks.

import Definitions.hex_8b.hex_20.Def_SscStackAccess
import Definitions.hex_5a.hex_d0.Def_SscSpreadTape
import Definitions.hex_e3.hex_21.Def_SscPost
import Definitions.hex_69.hex_63.Def_SscTensor

namespace Ssc.StackCode

/-- Two bits represent each input symbol. Stack zero holds the input or the output. -/
def initialBanks (k : ℕ) (word : List Symbol) : Banks (k+1) :=
  Fin.cases (word.flatMap symbolBits) (fun _ => [])

def binaryTape (word : List Symbol) := (word.flatMap symbolBits).map bit

noncomputable def inputNumbering {k : ℕ} {Q : Type} [Fintype Q] (entry : Q) : Numbering (k+1) Q :=
  numberingAt (.inputEnter entry)

/-- The first phase duplicates the raw input cells. The following finite control rewrites
them in place as two-bit symbols, initializes the delimiters and executes the program. -/
noncomputable def compile {k : ℕ} {Q : Type} [Fintype Q] (P : Program (k+1) Q) (entry : Q) :
    Machine (159+((inputNumbering (k:=k) entry).count+1)) :=
  sequenceTM spreadMachine (machine P (inputNumbering entry))

theorem binary_cons (x : Symbol) (w : List Symbol) :
    binaryTape (x::w)=bit (symbolPair x).1::bit (symbolPair x).2::binaryTape w := by
  cases x <;> simp [binaryTape,symbolBits,symbolPair]

theorem binary_length (w : List Symbol) : (binaryTape w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [binary_cons,ih]; omega

theorem binary_clean (w : List Symbol) : Symbol.blank ∉binaryTape w := Physical.bitsClean _

theorem pack_empty (n : ℕ) : packRows (List.replicate n ([] : List Bool))=List.replicate n Symbol.sep := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,packRows] at ih ⊢; exact ih

theorem pack_initial (k : ℕ) (word : List Symbol) :
    pack (initialBanks k word)=binaryTape word++List.replicate (k+1) Symbol.sep := by
  rw [pack,List.ofFn_succ]
  simp [initialBanks,packRows,List.replicate_succ,binaryTape,List.append_assoc]
  exact pack_empty k

theorem first_row (k : ℕ) (s : Banks (k+1)) :
    pack s=(s 0).map bit++(.sep::packRows (List.ofFn (fun i => s i.succ))) := by
  rw [pack,List.ofFn_succ]
  simp [packRows,List.append_assoc]

end Ssc.StackCode



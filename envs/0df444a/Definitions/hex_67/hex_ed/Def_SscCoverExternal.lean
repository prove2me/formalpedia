-- Prove2me | Definitions.hex_67.hex_ed.Def_SscCoverExternal
-- name    : SscCoverExternal
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:35:39.793138+00:00
-- url     : https://prove2.me/theorems/67ed7ef5-9e40-57ad-bd03-6506aa542d3a
-- title:
--   Input and output of the Set Cover machine
-- statement:
--   Parse the unary dimensions and incidence table, initialize the sparsifier, and write the optimum or infinity.

import Definitions.hex_9e.hex_a0.Def_SscCoverParameters
import Definitions.hex_9b.hex_d0.Def_SscCoverMinimum
import Definitions.hex_d6.hex_be.Def_SscCoverStream
import Definitions.hex_7a.hex_63.Def_SscMatrixTape

namespace Ssc.CoverExternal

open D1 WordCode WordFunction WordRecords SetMask TapeTask CoverQueryTask CoverTests CoverParameters

def extContext (w : List Bool) := rawWords (natWord (MatrixTape.field w)) (natWord (MatrixTape.field (MatrixTape.tail w)))
  (MatrixTape.packMatrix (MatrixTape.field (MatrixTape.tail w)) (MatrixTape.field w) (MatrixTape.tail (MatrixTape.tail (MatrixTape.tail w))))
def cfg (ctx : List Bool) (e q z : ℕ) :=
  let cur := framed ctx (natWord e)
  framed cur (framed (framed cur (natWord q)) (rawWords ctx (natWord z) []))
def opening (s : State) :=
  let w := s 0
  let n := MatrixTape.field w
  let m := MatrixTape.field (MatrixTape.tail w)
  let k := MatrixTape.field (MatrixTape.tail (MatrixTape.tail w))
  threeWords (cfg (extContext w) (ell n) (limit n m k) (groups n)) (emptyMask m) (natWord (n+1))
def closing (s : State) :=
  let n := (entry (start (start (s 0))) 0).length
  threeWords (CoverMinimum.finalValue n (s 2).length) [] []

variable {b : ℕ} {w : Store b→List Bool}
noncomputable def ctxCode (W : Routine w) : Routine (fun s=>extContext (w s)) :=
  let n := MatrixTape.first W
  let v := MatrixTape.rest W
  let m := MatrixTape.first v
  triple n m (MatrixTape.packRoutine m n (MatrixTape.rest (MatrixTape.rest v)))

noncomputable def openCode : Columns opening :=
  let w := argument (0:Fin 3)
  let n := MatrixTape.first w
  let t := MatrixTape.rest w
  let m := MatrixTape.first t
  let k := MatrixTape.first (MatrixTape.rest t)
  let ctx := ctxCode w
  let cur := framedWord ctx (ellCode n)
  let args := framedWord (framedWord cur (limitCode n m k)) (triple ctx (groupsCode n) (literal []))
  arguments (framedWord cur args) (noneSelected m) (plus n (constant 1))

noncomputable def closeCode : Columns closing := by
  let n := size (arg (firstWord (firstWord (argument (0:Fin 3)))) 0)
  let a := size (argument (2:Fin 3))
  let zeros := (noneSelected a).convert (g:=fun s=>List.replicate (s 2).length false) (fun s=>by simp [emptyMask,make])
  let answer := whenTrue (leTest a n) (join (literal [true]) zeros) (literal [])
  apply arguments (answer.convert ?_) (literal []) (literal [])
  intro s
  simp [CoverMinimum.finalValue]

theorem extCorrect {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) :
    extContext ((encodeCover k sets).flatMap symbolBits)=context sets := by
  simp only [extContext,MatrixTape.headerCover,MatrixTape.readField,MatrixTape.readTail,MatrixTape.packCorrect]
  rfl

def config {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) :=
  CoverStream.config sets (ell n) (limit n m k) (CoverNative.env sets (groups n))

theorem slotFirst (a b c : List Bool) : threeWords a b c 0=a := rfl
theorem slotLast (a b c : List Bool) : threeWords a b c 2=c := rfl

theorem begins {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) :
    opening (threeWords ((encodeCover k sets).flatMap symbolBits) [] [])=
      threeWords (config sets k) (write (∅:Finset (Fin m))) (natWord (n+1)) := by
  let w := (encodeCover k sets).flatMap symbolBits
  have h1 : MatrixTape.field w=n := by simp [w,MatrixTape.headerCover]
  have h2 : MatrixTape.field (MatrixTape.tail w)=m := by simp [w,MatrixTape.headerCover]
  have h3 : MatrixTape.field (MatrixTape.tail (MatrixTape.tail w))=k := by simp [w,MatrixTape.headerCover]
  change opening (threeWords w [] [])=_
  simp only [opening,slotFirst,h1,h2,h3,(show extContext w=context sets from extCorrect sets k),emptyEq]
  rfl

theorem ends {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k v : ℕ) :
    closing (threeWords (config sets k) [] (natWord v))=threeWords (CoverMinimum.finalValue n v) [] [] := by
  simp only [closing,config,CoverStream.config,FamilyFold.layout,CursorTask.config,slotFirst,slotLast,
    (split ..).1,context,atZero,lengthNat]

theorem dimensions {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) :
    let w := encodeCover k sets
    w.length=n+m+k+3+m*n ∧ Symbol.blank∉w := by
  intro w
  have clean (b : Bool) : bit b≠Symbol.blank := by cases b <;> decide
  constructor
  · simp [w,encodeCover,unary,List.length_flatMap]; omega
  · simp [w,encodeCover,unary,List.mem_flatMap,clean]

theorem cfgSpace {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) :
    let length := (config sets k).length
    (context sets).length≤length ∧ (CoverNative.env sets (groups n)).length≤length := by
  simp only [config,CoverStream.config,FamilyFold.layout,CursorTask.config,SparseFold.shared,DirectoryBudget.frameLength]
  omega

noncomputable def widthCode : Number (fun s : State=>CoverGuess.width (MatrixTape.field (s 0)) (groups (MatrixTape.field (s 0)))) :=
  let n := MatrixTape.first (argument (0:Fin 3))
  CoverGuess.widthCode n (groupsCode n)

end Ssc.CoverExternal



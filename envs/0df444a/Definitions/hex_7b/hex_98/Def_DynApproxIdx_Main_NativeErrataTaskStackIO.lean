-- Prove2me | Definitions.hex_7b.hex_98.Def_DynApproxIdx_Main_NativeErrataTaskStackIO
-- name    : DynApproxIdx_Main_NativeErrataTaskStackIO
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:35:58.154906+00:00
-- url     : https://prove2.me/theorems/7b98f89b-25fb-595e-8508-95d2795ac956
-- title:
--   Push and pop physical errata catalog task records
-- statement:
--   The program moves all six task fields between the registers and the real bounded stack. Both commands return the saved arena frame pointer and preserve unrelated memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame
import Definitions.hex_0a.hex_d0.Def_DynApproxIdx_Main_NativeErrataPruneCatalogTasks

namespace DynApproxIdx.Main.NativeErrataTaskStackIO
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataCatalogTasks (Task)
open NativeErrataPruneCatalogTasks (data)

structure Job where
  kind : ℕ
  budget : ℕ
  lowerReach : ℕ
  reach : ℕ
  table : ℕ
  count : ℕ

def Job.words (x : Job) := [x.kind,x.budget,x.lowerReach,x.reach,x.table,x.count]
def ofTask (table : ℕ) (t : Task) : Job :=
  match t with
  | .root k reach db => ⟨0,k,0,reach,table,db.length⟩
  | .layer k lowerReach reach db => ⟨1,k,lowerReach,reach,table,db.length⟩

def fields : List ℕ := [47,48,49,50,51,52]
def controls := ([47,48,49,50,51,52,61,62,63] : List ℕ).toFinset

def slot (base n : ℕ) := base+6*n
def enter := cmds [.set 62 (reg 63),.set 63 (reg 59+6*reg 61)]
def leave := Cmd.set 63 (reg 62)
def pop := Cmd.seq (.set 61 (reg 61-1))
  (.seq enter (.seq (NativeErrataCallFrame.restore 0 fields) leave))
def push := Cmd.seq enter (.seq (NativeErrataCallFrame.save 0 fields) (.seq leave (incr 61)))

def layout (base size frame : ℕ) (s : NatState) : Prop := s.mem 59=base ∧ s.mem 61=size ∧ s.mem 63=frame

def Spec : Prop :=
  (∀ (R base n frame : ℕ) (x : Job) (s : NatState),
    layout base (n+1) frame s → 128 ≤ base → slot base (n+1) < R → frame < R →
    wordsAt s.mem (slot base n) x.words → (∀v∈x.words,v < R) →
    ∃ d,BEval R pop s 10 d ∧ layout base n frame d ∧ fields.map d.mem=x.words ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j∉controls → d.mem j=s.mem j) ∧
  (∀ (R base n frame : ℕ) (x : Job) (s : NatState),
    layout base n frame s → 128 ≤ base → slot base (n+1) < R → frame < R →
    fields.map s.mem=x.words → (∀v∈x.words,v < R) →
    ∃ d,BEval R push s 10 d ∧ layout base (n+1) frame d ∧ wordsAt d.mem (slot base n) x.words ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j≠61 → j≠62 → (j < slot base n ∨ slot base (n+1) ≤ j) → d.mem j=s.mem j) ∧
  pop.room ∧ push.room
end DynApproxIdx.Main.NativeErrataTaskStackIO



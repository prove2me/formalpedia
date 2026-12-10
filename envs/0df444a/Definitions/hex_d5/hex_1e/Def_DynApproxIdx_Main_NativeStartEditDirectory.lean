-- Prove2me | Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
-- name    : DynApproxIdx_Main_NativeStartEditDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:38:06.856827+00:00
-- url     : https://prove2.me/theorems/d51e2b1c-4934-5b44-8e70-ea5f19a2b981
-- title:
--   Initialize the edit-directory controls from the physical base letter edit
-- statement:
--   The actual edit ingress selects the proper insertion or deletion buffer and writes the canonical letter. Five physical stores set the first directory position and its patch controls, preserving the dictionary, width plane and inverse alphabet.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory
import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress

namespace DynApproxIdx.Main.NativeStartEditDirectory
open RangeTree.RAM DirectoryParseRepair NativeLetterIngress NativeNumericFormation NativePatchRelay SignatureArena OrderedNameTable
open RangeTree.RAM.Expr (reg)

def middle (e : Edit) (bo bn : ℕ) := match e with | .insertion _ => bn | .deletion => bo
def before (e : Edit) (id : ℕ) := List.replicate e.oldLength id
def after (e : Edit) (id : ℕ) := List.replicate e.newLength id
def writes : Finset ℕ := {passCell,cutCell,removeCell,arrayCell,lengthCell}

def controls := Cmd.seq (.store (.lit passCell) 0)
  (.seq (.store (.lit cutCell) (reg 45)) (.seq (.store (.lit removeCell) (reg 60))
  (.seq (.store (.lit arrayCell) (reg 59)) (.store (.lit lengthCell) (reg 61)))))
def program := Cmd.seq NativeLetterIngress.program controls

structure Prepared (R B top wb bo bn row rb i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit) (T : List ℕ)
    (s u d : NatState) (words : ℕ) (L' : List ParseSymbol) : Prop where
  entered : Result R B top wb (middle e bo bn) row rb i t L e T s u words L'
  controls : d.mem passCell=0 ∧ d.mem cutCell=i ∧ d.mem removeCell=e.oldLength ∧ d.mem arrayCell=row ∧ d.mem lengthCell=e.newLength
  buffers : d.mem DualPatchFringes.oldMiddle=bo ∧ d.mem DualPatchFringes.newMiddle=bn ∧
    wordsAt d.mem bo (source (spelling L') (fun _=>false) (before e (u.mem 56))) ∧
    wordsAt d.mem bn (source (spelling L') (fun _=>false) (after e (u.mem 56)))
  retained : wordsAt d.mem row (retainedRow (u.mem 56))
  dictionary : rootAt (e.radix B) R (top+words) d (d.mem 137) ((e.dictionary t).map encode)
  dictHigh : highAt d (d.mem 137) ((e.dictionary t).map encode)
  widths : widthPlane wb d.mem L'
  inverse : inverseAt rb d.mem L'
  frame : ∀j,j∉writes → d.mem j=u.mem j

def Spec := (∀ (R B top wb bo bn row rb p i : ℕ) (t : Table) (L : List ParseSymbol) (e : Edit)
    (base : Option Bin) (T : List ℕ) (s : NatState),
  Input R B top wb (middle e bo bn) row rb p i t L e base T s →
  s.mem DualPatchFringes.oldMiddle=bo → s.mem DualPatchFringes.newMiddle=bn →
  ∃ (cost words : ℕ) (u d : NatState) (L' : List ParseSymbol),cost≤duration t base e+5 ∧ words≤allocated t e ∧
    BEval R program s cost d ∧ d.input=s.input ∧ d.output=s.output ∧ Prepared R B top wb bo bn row rb i t L e T s u d words L') ∧ program.room
end DynApproxIdx.Main.NativeStartEditDirectory



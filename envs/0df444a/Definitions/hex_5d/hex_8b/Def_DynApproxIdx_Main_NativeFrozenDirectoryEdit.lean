-- Prove2me | Definitions.hex_5d.hex_8b.Def_DynApproxIdx_Main_NativeFrozenDirectoryEdit
-- name    : DynApproxIdx_Main_NativeFrozenDirectoryEdit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:16:48.880956+00:00
-- url     : https://prove2.me/theorems/5d8b5afa-f52e-5fa8-8694-d66db79f5bf6
-- title:
--   Null-aware native update of a frozen anchor coordinate directory
-- statement:
--   Perform a complete stable-ID retirement or a suffix position shift on the actual frozen directory, including read-only detection of unchanged results and persistent update.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_44.hex_86.Def_DynApproxIdx_Main_MeasuredAnchorRetirementSearch

namespace DynApproxIdx.Main.NativeFrozenDirectoryEdit
open MeasuredAnchorRAMLookup MeasuredAnchorArena MeasuredAnchorPathCopy MeasuredAnchorRetirementSearch RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell)

inductive Edit where | shift (insert : Bool) | retire deriving DecidableEq

def axis : Edit→Axis | .shift _=>.letters | .retire=>.rows
def item : Edit→Payload→Payload | .shift ins=>shiftedItem ins | .retire=>retiredItem
def plan : Edit→Tree→ℕ→Option ℕ
  | .shift _,t,p=>if p<weight .letters t then some p else none
  | .retire,t,p=>findId t p

def repaired (e : Edit) (q : ℕ) (t : Tree) :=
  replaceAt (axis e) q (item e (target (axis e) q t)) t

def edited (e : Edit) (p : ℕ) (t : Tree) := (plan e t p).elim t (fun q=>repaired e q t)
def freshWords (e : Edit) (p : ℕ) (t : Tree) :=
  (plan e t p).elim 0 (fun q=>9*pathNodes (axis e) q t)
def answer (e : Edit) (p : ℕ) (t : Tree) := match e with
  | .shift _=>0 | .retire=>codeOf (findId t p)

def keyExpr : Edit→Expr | .shift _=>reg 48 | .retire=>reg 46-1
def rawExpr : Edit→Expr | .shift true=>cell 50 7+1 | .shift false=>cell 50 7-1 | .retire=>cell 50 7
def liveExpr : Edit→Expr | .shift _=>cell 50 8 | .retire=>0
def firstExpr : Edit→Expr | .shift ins=>rawExpr (.shift ins) | .retire=>cell 50 4
def secondExpr : Edit→Expr | .shift _=>cell 50 5 | .retire=>0

def loadArgs (e : Edit) := Cmd.seq (.set 7 (rawExpr e)) (.seq (.set 8 (liveExpr e))
  (.seq (.set 9 (firstExpr e)) (.seq (.set 10 (secondExpr e))
    (.seq (.set 11 (cell 50 7)) (.set 12 (cell 50 8))))))
def restoreRoot (e : Edit) := Cmd.seq (.set 51 (keyExpr e)) (.seq (.set 50 (reg 47)) (.set 47 (reg 6)))
def applyCmd (e : Edit) := Cmd.seq (search (axis e) .letters (keyExpr e))
  (.seq (loadArgs e) (.seq (restoreRoot e) (copyCmd (axis e))))
def nonempty : Edit→Cmd
  | .shift ins=>.seq (.set 46 0) (.ifLt (reg 48) (cell 47 7) (applyCmd (.shift ins)) .skip)
  | .retire=>.seq locateCmd (.ifLt 0 (reg 46) (applyCmd .retire) .skip)
/-- Both operations accept a null root. Nonzero roots are immutable pointers
into the measured arena. Register 47 is the returned current root and 6
is the first free word. Retirement additionally returns its stable ID in 46. -/
def editCmd (e : Edit) := Cmd.ifLt 0 (reg 47) (nonempty e) (.set 46 0)

def ordinary (i : ℕ) := (i<6 ∨ 12 < i) ∧ i≠46 ∧ i≠47 ∧ i≠50 ∧ i≠51 ∧ i≠52
def frame (s d : NatState) (lo hi : ℕ) := d.input=s.input ∧ d.output=s.output ∧
  ∀ i,ordinary i → (i<lo ∨ hi ≤ i) → d.mem i=s.mem i

def Ran (e : Edit) (cmd : Cmd) (R top p center : ℕ) (s : NatState) (t : Tree) (budget : ℕ := 36*(height t+2)) :=
  let fresh :=freshWords e center t
  ∃ k d,BEval R cmd s k d ∧ k ≤ budget ∧ frame s d top (top+fresh) ∧
    d.mem 6=top+fresh ∧ d.mem 47=(if (plan e t center).isSome then top else p) ∧ d.mem 46=answer e center t ∧
    placed R (top+fresh) d.mem (d.mem 47) (edited e center t)

end DynApproxIdx.Main.NativeFrozenDirectoryEdit



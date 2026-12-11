-- Prove2me | Definitions.hex_7d.hex_93.Def_DynApproxIdx_Main_NativeQueryInputHeader
-- name    : DynApproxIdx_Main_NativeQueryInputHeader
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:22:44.028579+00:00
-- url     : https://prove2.me/theorems/7d935d37-cf92-57b4-96e8-92f3523f76e9
-- title:
--   Save and restore the decoded fixed-scale query
-- statement:
--   Two native commands save the raw pattern size and query kind and restore the four arguments of the exact fallback.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_30.hex_09.Def_DynApproxIdx_Main_NativeSealPermanentEdit

namespace DynApproxIdx.Main.NativeQueryInputHeader
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header)

/-- The permanent edit window controls in these slots are inactive during
the transient query. The original size and tag survive the parse. -/
def lengthCell : ℕ := 155
def tagCell : ℕ := 156
def save := Cmd.seq (.store (.lit lengthCell) (reg 0)) (.store (.lit tagCell) (reg 4))
def restore := FixedScaleController.setAll
  [(0,.load (.lit lengthCell)),(4,.load (.lit tagCell)),(5,.load (.lit (header+3))),(6,.load (.lit header))]

def Spec : Prop :=
  (∀ (R m tag : ℕ) (s : NatState),160 < R → m< R → tag< R → s.mem 0=m → s.mem 4=tag →
    ∃ d,BEval R save s 2 d ∧ d.mem lengthCell=m ∧ d.mem tagCell=tag ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠lengthCell → j≠tagCell → d.mem j=s.mem j) ∧
  (∀ (R m tag n k : ℕ) (s : NatState),160 < R → m< R → tag< R → n< R → k< R →
    s.mem lengthCell=m → s.mem tagCell=tag → s.mem (header+3)=n → s.mem header=k →
    ∃ d,BEval R restore s 4 d ∧ d.mem 0=m ∧ d.mem 4=tag ∧ d.mem 5=n ∧ d.mem 6=k ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉([0,4,5,6] : List ℕ) → d.mem j=s.mem j) ∧
  save.room ∧ restore.room
end DynApproxIdx.Main.NativeQueryInputHeader



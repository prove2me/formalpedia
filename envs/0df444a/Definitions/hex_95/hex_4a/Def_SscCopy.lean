-- Prove2me | Definitions.hex_95.hex_4a.Def_SscCopy
-- name    : SscCopy
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:34.5397+00:00
-- url     : https://prove2.me/theorems/954a4205-a41a-5aa4-96c9-c64e40b76d10
-- title:
--   A protected adjacent copy on the four-symbol TM
-- statement:
--   Duplicate a whole self-delimiting encoded word, including internal separators, beside its source by tracking one temporary blank and carrying a symbol in the finite control.

import Definitions.hex_e6.hex_0f.Def_SscTapes
import Mathlib.Logic.Equiv.Fin.Basic

namespace Ssc

def symbolIndex : Symbol → Fin 4
  | .blank => 0
  | .zero => 1
  | .one => 2
  | .sep => 3

def indexSymbol (i : Fin 4) : Symbol :=
  match i.val with
  | 0 => .blank
  | 1 => .zero
  | 2 => .one
  | _ => .sep

abbrev CopyControl := Fin 9 × Fin 4
def copyLabel (phase : Fin 9) (x : Symbol) : Fin 36 := finProdFinEquiv (phase,symbolIndex x)

/-- A blank separates source and destination. One more blank temporarily marks the
current source cell. The carried symbol includes separators occurring inside the input. -/
def copyAction (state : CopyControl) (x : Symbol) : Option (CopyControl × Turing.TM0.Stmt Symbol) :=
  let (phase,held) := state
  match phase.val with
  | 0 => if x=.blank then some ((8,0),.move .right) else some ((1,symbolIndex x),.write .blank)
  | 1 => some ((2,held),.move .right)
  | 2 => some ((if x=.blank then 3 else 2,held),.move .right)
  | 3 => if x=.blank then some ((4,held),.write (indexSymbol held)) else some ((3,held),.move .right)
  | 4 => some ((5,held),.move .left)
  | 5 => some ((if x=.blank then 6 else 5,held),.move .left)
  | 6 => if x=.blank then some ((7,held),.write (indexSymbol held)) else some ((6,held),.move .left)
  | 7 => some ((0,0),.move .right)
  | _ => none

def copyMachine : Machine 35 := fun state x =>
  (copyAction (finProdFinEquiv.symm state) x).map (fun a => (finProdFinEquiv a.1,a.2))

def copyCfg (phase : Fin 9) (held : Symbol) (left right : List Symbol) (pos : ℤ) : Cfg 35 × ℤ :=
  (⟨copyLabel phase held,Turing.Tape.mk₂ left right⟩,pos)

end Ssc



-- Prove2me | Definitions.hex_5a.hex_d0.Def_SscSpreadTape
-- name    : SscSpreadTape
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:12.340314+00:00
-- url     : https://prove2.me/theorems/5ad06b3b-59ec-5336-aa7d-60b2ed92c18e
-- title:
--   Preparing two physical tape tracks from an ordinary word
-- statement:
--   A fixed 160-state TM shifts the processed prefix left one cell at each round. It duplicates every symbol, including internal separators, and finishes with the head on the first work-track cell.

import Definitions.hex_02.hex_76.Def_SscFillTrack

namespace Ssc

abbrev SpreadControl := Fin 10 × (Fin 4 × Fin 4)
def spreadEncode (c : SpreadControl) : Fin 160 := finProdFinEquiv (c.1,finProdFinEquiv c.2)
def spreadDecode (n : Fin 160) : SpreadControl :=
  let c := finProdFinEquiv.symm (n : Fin (10*16))
  (c.1,finProdFinEquiv.symm c.2)

@[simp] theorem spreadDecode_encode (c : SpreadControl) : spreadDecode (spreadEncode c)=c := by
  simp [spreadDecode,spreadEncode]

/-- Shift the processed prefix left one place, inserting the current symbol twice.
A blank marks the source cell while the finite control carries the two required symbols. -/
def spreadAction (state : SpreadControl) (x : Symbol) : Option (SpreadControl × Turing.TM0.Stmt Symbol) :=
  let ⟨phase,orig,carry⟩ := state
  match phase.val with
  | 0 => if x=.blank then some ((7,0,0),.move .left) else some ((1,symbolIndex x,symbolIndex x),.write .blank)
  | 1 => some ((2,orig,carry),.move .left)
  | 2 => if x=.blank then some ((4,orig,0),.write (indexSymbol carry)) else some ((3,orig,symbolIndex x),.write (indexSymbol carry))
  | 3 => some ((2,orig,carry),.move .left)
  | 4 => some ((5,orig,0),.move .right)
  | 5 => if x=.blank then some ((6,0,0),.write (indexSymbol orig)) else some ((5,orig,0),.move .right)
  | 6 => some ((0,0,0),.move .right)
  | 7 => if x=.blank then some ((8,0,0),.move .right) else some ((7,0,0),.move .left)
  | 8 => some ((9,0,0),.move .right)
  | _ => none

def spreadMachine : Machine 159 := fun q x =>
  (spreadAction (spreadDecode q) x).map (fun a => (spreadEncode a.1,a.2))

def spreadLabel (phase : Fin 10) (x y : Symbol) := spreadEncode (phase,symbolIndex x,symbolIndex y)
def spreadCfg (phase : Fin 10) (x y : Symbol) (L R : List Symbol) (p : ℤ) : Cfg 159 × ℤ :=
  (⟨spreadLabel phase x y,Turing.Tape.mk₂ L R⟩,p)

end Ssc



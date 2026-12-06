-- Prove2me | Definitions.hex_02.hex_76.Def_SscFillTrack
-- name    : SscFillTrack
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:59.689344+00:00
-- url     : https://prove2.me/theorems/0276c1e9-132b-580e-9f96-a8ca1ce35a87
-- title:
--   Single-tape initialization of a vertex-query work track
-- statement:
--   A 28-state TM copies a stored query onto adjacent work cells and returns to the first copied symbol.

import Definitions.hex_95.hex_4a.Def_SscCopy
import Definitions.hex_de.hex_08.Def_SscTrack

namespace Ssc

/-- Pairs of a saved source symbol and an initially blank work cell. -/
def queryTrack (word : List Symbol) : List Symbol := word.flatMap (fun x => [x,.blank])

def filledTrack (word : List Symbol) : List Symbol := word.flatMap (fun x => [x,x])

/-- Read a query from alternate source cells, copy it onto the adjacent work cells,
and return to the first work cell. Separators are ordinary input symbols. -/
def fillAction (state : Fin 7 × Fin 4) (x : Symbol) :
    Option ((Fin 7 × Fin 4) × Turing.TM0.Stmt Symbol) :=
  let (phase,b) := state
  match phase.val with
  | 0 => if x=.blank then some ((3,0),.move .left) else some ((1,symbolIndex x),.move .right)
  | 1 => some ((2,0),.write (indexSymbol b))
  | 2 => some ((0,0),.move .right)
  | 3 => if x=.blank then some ((5,0),.move .right) else some ((4,0),.move .left)
  | 4 => some ((3,0),.move .left)
  | 5 => some ((6,0),.move .right)
  | _ => none

def fillMachine : Machine 27 := fun s x =>
  (fillAction (finProdFinEquiv.symm s) x).map (fun a => (finProdFinEquiv a.1,a.2))

def fillLabel (phase : Fin 7) (held : Symbol) : Fin 28 := finProdFinEquiv (phase,symbolIndex held)

def fillCfg (phase : Fin 7) (held : Symbol) (L R : List Symbol) (p : ℤ) : Cfg 27 × ℤ :=
  (⟨fillLabel phase held,Turing.Tape.mk₂ L R⟩,p)

/-- The head is on the first work cell after initialization, at address one relative
to the first saved symbol. -/
def filledTape (word : List Symbol) : Turing.Tape Symbol := (Turing.Tape.mk₂ [] (filledTrack word)).move .right

end Ssc



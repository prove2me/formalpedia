-- Prove2me | Definitions.hex_25.hex_62.Def_Tile_Construction_Return_BodyGrammar_grp
-- name    : Tile_Construction_Return_BodyGrammar_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:08:08.879822+00:00
-- url     : https://prove2.me/theorems/256288e2-ba83-43c3-8f58-0741eff6564c
-- title:
--   Return.BodyGrammar and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Return.SourceLabel`, `Tile.Construction.Return.BodyGrammar`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/SourceLabel.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/BodyGrammar.lean

import Definitions.hex_5d.hex_0e.Def_Tile_Construction_Labels_CDprimeString_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.String.Basic

-- source: Tile.Construction.Return.SourceLabel
section

set_option autoImplicit false

namespace Tile.Construction.Return.Source

/-- The RET names needed by the first-nine-character census. -/
inductive SourceLabel where
  | prbClimb
  | retWire (body : String)
  | seedLink
  | centre
  deriving DecidableEq

namespace SourceLabel

def spell : SourceLabel → String
  | .prbClimb => "c43-r1-PRB:win-climb[in]"
  | .retWire body => "c43-r1-RET:" ++ ("ret[" ++ (body ++ "]"))
  | .seedLink => "c43-r1-RET:seed-link"
  | .centre => "c43-r1-RET:R5-centre-port[]"

end SourceLabel

inductive NonCentreLabel where
  | prbClimb
  | retWire (body : String)
  | seedLink

namespace NonCentreLabel

def toSource : NonCentreLabel → SourceLabel
  | .prbClimb => .prbClimb
  | .retWire body => .retWire body
  | .seedLink => .seedLink

end NonCentreLabel

/-- The distinguished index is the only path to the centre constructor. -/
def decodeWith {n : Nat} (ci : Fin n)
    (other : Fin n → NonCentreLabel) (i : Fin n) : SourceLabel :=
  if i = ci then .centre else (other i).toSource

end Tile.Construction.Return.Source



end

-- source: Tile.Construction.Return.BodyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Return.BodyGrammar

inductive Digit where
  | d0 | d1 | d2 | d3 | d4 | d5 | d6 | d7 | d8 | d9
  deriving DecidableEq, Repr

def Digit.text : Digit → String
  | .d0 => "0"
  | .d1 => "1"
  | .d2 => "2"
  | .d3 => "3"
  | .d4 => "4"
  | .d5 => "5"
  | .d6 => "6"
  | .d7 => "7"
  | .d8 => "8"
  | .d9 => "9"

def Digit.fromNat : Nat → Digit
  | 0 => .d0
  | 1 => .d1
  | 2 => .d2
  | 3 => .d3
  | 4 => .d4
  | 5 => .d5
  | 6 => .d6
  | 7 => .d7
  | 8 => .d8
  | _ => .d9

def digitsText : List Digit → String
  | [] => ""
  | d :: ds => d.text ++ digitsText ds

/-- Source order of decimal words followed by a closing bracket:
a second digit sorts before that bracket. Installed limits are at most 91. -/
def numeralsBelow (limit : Nat) : List (List Digit) :=
  (if limit = 0 then [] else [[.d0]]) ++
    (List.range 9).flatMap (fun a =>
      ((List.range 10).filter (fun b => decide ((a + 1) * 10 + b < limit))).map
        (fun b => [Digit.fromNat (a + 1), Digit.fromNat b]) ++
      (if a + 1 < limit then [[Digit.fromNat (a + 1)]] else []))

def numeralAt (limit rank : Nat) : List Digit :=
  ((numeralsBelow limit)[rank]?).getD [.d0]

inductive Port where
  | aEntry | ainCont | ainFork | ainStop
  | bEntry | binCont | binFork | binStop
  | dCont | dEntry | dGate | dStop | konn
  deriving DecidableEq, Repr

def Port.text : Port → String
  | .aEntry => "A,entry"
  | .ainCont => "Ain,cont"
  | .ainFork => "Ain,fork-in"
  | .ainStop => "Ain,stop"
  | .bEntry => "B,entry"
  | .binCont => "Bin,cont"
  | .binFork => "Bin,fork-in"
  | .binStop => "Bin,stop"
  | .dCont => "D,cont"
  | .dEntry => "D,entry"
  | .dGate => "D,gate"
  | .dStop => "D,stop"
  | .konn => "konn"

def portAt : Nat → Port
  | 0 => .aEntry
  | 1 => .ainCont
  | 2 => .ainFork
  | 3 => .ainStop
  | 4 => .bEntry
  | 5 => .binCont
  | 6 => .binFork
  | 7 => .binStop
  | 8 => .dCont
  | 9 => .dEntry
  | 10 => .dGate
  | 11 => .dStop
  | _ => .konn

inductive Body where
  | chain (family : Tile.Construction.Labels.SourceSpell.ChainFamily) (digits : List Digit)
  | port (name : Port)
  deriving DecidableEq, Repr

def Body.spell : Body → String
  | .chain family digits => family.tupleText ++ ("," ++ digitsText digits)
  | .port name => name.text

/-- Nine source chain ranges, followed by thirteen direct ports. -/
def bodyAt (i : Nat) : Body :=
  if i < 41 then .chain .acont (numeralAt 39 (i - 2))
  else if i < 49 then .chain .ain (numeralAt 8 (i - 41))
  else if i < 61 then .chain .astop (numeralAt 12 (i - 49))
  else if i < 93 then .chain .bcont (numeralAt 32 (i - 61))
  else if i < 111 then .chain .bin (numeralAt 18 (i - 93))
  else if i < 139 then .chain .bstop (numeralAt 28 (i - 111))
  else if i < 151 then .chain .c (numeralAt 12 (i - 139))
  else if i < 185 then .chain .dcont (numeralAt 34 (i - 151))
  else if i < 276 then .chain .start (numeralAt 91 (i - 185))
  else .port (portAt (i - 276))

end Tile.Construction.Return.BodyGrammar



end



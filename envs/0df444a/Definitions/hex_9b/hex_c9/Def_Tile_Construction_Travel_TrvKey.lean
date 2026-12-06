-- Prove2me | Definitions.hex_9b.hex_c9.Def_Tile_Construction_Travel_TrvKey
-- name    : Tile_Construction_Travel_TrvKey
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:11:45.358602+00:00
-- url     : https://prove2.me/theorems/9bc922af-11cb-4ef8-8132-4b227dd1bc28
-- title:
--   Tile.Construction.Travel.TrvKey
-- statement:
--   Structural TRAVEL-v2 key classes.
--
--   Definition layer of module `Tile.Construction.Travel.TrvKey` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/TrvKey.lean

import Mathlib.Tactic

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvKey

inductive Mode where
  | D | T
  deriving DecidableEq, Repr

instance : Fintype Mode :=
  Fintype.ofEquiv Bool
    { toFun := fun
        | false => .D
        | true => .T
      invFun := fun
        | .D => false
        | .T => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro m; cases m <;> rfl }

inductive Key where
  | contD | contT
  | nextD | nextT
  | delayD | delayT
  | tdmD | tdmT
  | tdn0 | tdn1 | tdn3
  deriving DecidableEq, Repr

/-- Enumerate the eleven structural TRAVEL-v2 source key classes. -/
def keyFinEquiv : Fin 11 ≃ Key where
  toFun i := match i.val with
    | 0 => .contD
    | 1 => .contT
    | 2 => .nextD
    | 3 => .nextT
    | 4 => .delayD
    | 5 => .delayT
    | 6 => .tdmD
    | 7 => .tdmT
    | 8 => .tdn0
    | 9 => .tdn1
    | _ => .tdn3
  invFun
    | .contD => 0
    | .contT => 1
    | .nextD => 2
    | .nextT => 3
    | .delayD => 4
    | .delayT => 5
    | .tdmD => 6
    | .tdmT => 7
    | .tdn0 => 8
    | .tdn1 => 9
    | .tdn3 => 10
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro k; cases k <;> rfl

instance : Fintype Key := Fintype.ofEquiv (Fin 11) keyFinEquiv

inductive Receiver where
  | trv (mode : Mode)
  | delay (mode : Mode)
  | tdm (mode : Mode)
  | tdn (pass : Fin 12)
  deriving DecidableEq, Repr, Fintype

def keyName : Key → String
  | .contD => "TRVcD"
  | .contT => "TRVcT"
  | .nextD => "TRVnD"
  | .nextT => "TRVnT"
  | .delayD => "TRVdlyD"
  | .delayT => "TRVdlyT"
  | .tdmD => "TRVtdmD"
  | .tdmT => "TRVtdmT"
  | .tdn0 => "TRVtdn0"
  | .tdn1 => "TRVtdn1"
  | .tdn3 => "TRVtdn3"

def receiver : Key → Receiver
  | .contD => .trv .D
  | .contT => .trv .T
  | .nextD => .trv .D
  | .nextT => .trv .T
  | .delayD => .delay .D
  | .delayT => .delay .T
  | .tdmD => .tdm .D
  | .tdmT => .tdm .T
  | .tdn0 => .tdn ⟨0, by decide⟩
  | .tdn1 => .tdn ⟨3, by decide⟩
  | .tdn3 => .tdn ⟨9, by decide⟩

end Tile.Construction.Travel.TrvKey



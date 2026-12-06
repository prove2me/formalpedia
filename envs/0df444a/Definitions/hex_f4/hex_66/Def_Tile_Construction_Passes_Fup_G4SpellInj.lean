-- Prove2me | Definitions.hex_f4.hex_66.Def_Tile_Construction_Passes_Fup_G4SpellInj
-- name    : Tile_Construction_Passes_Fup_G4SpellInj
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:41:47.492011+00:00
-- url     : https://prove2.me/theorems/f4669125-9f23-46f7-a8ce-14c4ab1e3029
-- title:
--   Tile.Construction.Passes.Fup.G4SpellInj
-- statement:
--   G4-d: the FUP spelling is injective on the occurring labels (grammar lemma).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.G4SpellInj` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/G4SpellInj.lean

import Definitions.hex_7c.hex_14.Def_Tile_Construction_Passes_Fup_TypedFamily

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4SpellInj

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm fanBody fanLnBody)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

/-- One constructor per family of decoded labels. -/
inductive Fam
  | lo (j : Fin 9) (p : Parity) (n : ℕ)
  | ln (j : Fin 9) (p : Parity) (e : Fin 2)
  | bi (j : Fin 9) (p : Parity)
  | cp (j : Fin 9) (p : Parity)
  | branch (j : Fin 9) (p : Parity) (b : Bool)
  | q (j : Fin 9) (p : Parity) (b : Bool)
  | d (j : Fin 9) (p : Parity) (b : Bool)
  | sa (j : Fin 9) (p : Parity) (b : Bool)
  | gIn (j : Fin 9) (p : Parity)
  | gEdge (j : Fin 9) (p : Parity) (i : Fin 62)
  | gFork (j : Fin 9) (p : Parity)
  | reset (j : Fin 9) (p : Parity)
  | store (j : Fin 9) (p : Parity) (b : Bool) (e : StoreEdge)
  | np (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ)
  | jog (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2)
  | drop (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2)
  | rep (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ)
  | ret (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ)
  | bridge (j : Fin 9) (p : Parity) (b : Bool) (k : Fin 2) (o : Bool)
  | shNp (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ)
  | shRet (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ)
  | tEdge (j : Fin 9) (p : Parity) (i : ℕ)
  | tFork (j : Fin 9) (p : Parity)
  | lStart (j : Fin 9) (p : Parity) (f : Bool)
  | lEdge (j : Fin 9) (p : Parity) (f : Bool) (i : ℕ)
  | wIn (j : Fin 9) (p : Parity)
  | wEdge (j : Fin 9) (p : Parity) (i : ℕ)
  | wArr (j : Fin 9) (p : Parity)
  | uStart (j : Fin 9) (p : Parity)
  | hEdge (j : Fin 9) (p : Parity) (i : ℕ)
  | shLow (j : Fin 9) (p : Parity) (f : Bool) (i k : ℕ)
  | shHead (j : Fin 9) (p : Parity) (i k : ℕ)
  | fanLn (p : Parity)

/-- The FUP label of a family member. -/
def toLab : Fam → FupLab
  | .lo j p n => .pass j (.inl (.rdr p idS (.lo false n)))
  | .ln j p e => .pass j (.inl (.rdr p idS (.ln e)))
  | .bi j p => .pass j (.inl (.rdr p idS .bi))
  | .cp j p => .pass j (.inl (.rdr p idS .cp))
  | .branch j p b => .pass j (.inl (.rdr p idS (.branch b)))
  | .q j p b => .pass j (.inl (.rdr p idS (.q b)))
  | .d j p b => .pass j (.inl (.rdr p idS (.d b)))
  | .sa j p b => .pass j (.inl (.rdr p idS (.sa b)))
  | .gIn j p => .pass j (.inl (.rdr p idS (.guide .entrance)))
  | .gEdge j p i => .pass j (.inl (.rdr p idS (.guide (.edge i))))
  | .gFork j p => .pass j (.inl (.rdr p idS (.guide .fork)))
  | .reset j p => .pass j (.inl (.rdr p idS .reset))
  | .store j p b e => .pass j (.inl (.prv p idS b (.store e)))
  | .np j p b n => .pass j (.inl (.prv p idS b (.northPath n)))
  | .jog j p b e => .pass j (.inl (.prv p idS b (.evenJog e)))
  | .drop j p b e => .pass j (.inl (.prv p idS b (.evenDrop e)))
  | .rep j p b n => .pass j (.inl (.prv p idS b (.oddRepair n)))
  | .ret j p b n => .pass j (.inl (.prv p idS b (.returnPath n)))
  | .bridge j p b k o => .pass j (.inl (.prv p idS b (.bridge k o)))
  | .shNp j p b n k => .pass j (.inl (.prv p idS b (.shear (.northPath n) k)))
  | .shRet j p b n k => .pass j (.inl (.prv p idS b (.shear (.returnPath n) k)))
  | .tEdge j p i => .pass j (.inr (p, .D, .tailEdge i))
  | .tFork j p => .pass j (.inr (p, .D, .tailFork))
  | .lStart j p f => .pass j (.inr (p, .D, .lowerStart f))
  | .lEdge j p f i => .pass j (.inr (p, .D, .lowerEdge f i))
  | .wIn j p => .pass j (.inr (p, .D, .westIn))
  | .wEdge j p i => .pass j (.inr (p, .D, .westEdge i))
  | .wArr j p => .pass j (.inr (p, .D, .westArrive))
  | .uStart j p => .pass j (.inr (p, .D, .upperStart))
  | .hEdge j p i => .pass j (.inr (p, .D, .headEdge i))
  | .shLow j p f i k => .pass j (.inr (p, .D, .shear (.lowerEdge f i) k))
  | .shHead j p i k => .pass j (.inr (p, .D, .shear (.headEdge i) k))
  | .fanLn p => .fanLn p

/-- A station label's spelling after `c43-r1-FUP{side}:` (as `spellF.spellLL`). -/
def tailLL (j : Fin 9) (p : Parity) (b : Bool) : LL → String
  | .lo nxt n => bodyL (stName j) (keyName j) p b (.lo nxt n)
  | .ln e => bodyL (stName j) (keyName j) p b (.ln e)
  | .bi => bodyL (stName j) (keyName j) p b .bi
  | .cp => bodyL (stName j) (keyName j) p b .cp
  | .branch b' => bodyL (stName j) (keyName j) p b (.branch b')
  | .q b' => bodyL (stName j) (keyName j) p b (.q b')
  | .d b' => bodyL (stName j) (keyName j) p b (.d b')
  | .sa b' => bodyL (stName j) (keyName j) p b (.sa b')
  | .store e => bodyL (stName j) (keyName j) p b (.store e)
  | .northPath n => bodyL (stName j) (keyName j) p b (.northPath n)
  | .evenJog e => bodyL (stName j) (keyName j) p b (.evenJog e)
  | .evenDrop e => bodyL (stName j) (keyName j) p b (.evenDrop e)
  | .oddRepair n => bodyL (stName j) (keyName j) p b (.oddRepair n)
  | .returnPath n => bodyL (stName j) (keyName j) p b (.returnPath n)
  | .bridge k o => bodyL (stName j) (keyName j) p b (.bridge k o)
  | .guide g => bodyL (stName j) (keyName j) p b (.guide g)
  | .reset => bodyL (stName j) (keyName j) p b .reset
  | .shear l k => "shear[fup," ++ ("c43-r1-" ++ bodyL (stName j) (keyName j) p b l) ++ "," ++
                      toString k ++ "]"
  | .missing => "<missing-crossing>"

/-- A route label's spelling after `c43-r1-FUP{side}:` (as `spellF.spellLR`). -/
def tailLR (j : Fin 9) (p : Parity) : LR → String
  | .resetStart => bodyR (keyName j) p .resetStart
  | .tailEdge i => bodyR (keyName j) p (.tailEdge i)
  | .tailFork => bodyR (keyName j) p .tailFork
  | .lowerStart f => bodyR (keyName j) p (.lowerStart f)
  | .lowerEdge f i => bodyR (keyName j) p (.lowerEdge f i)
  | .westIn => bodyR (keyName j) p .westIn
  | .westEdge i => bodyR (keyName j) p (.westEdge i)
  | .westArrive => bodyR (keyName j) p .westArrive
  | .upperStart => bodyR (keyName j) p .upperStart
  | .headEdge i => bodyR (keyName j) p (.headEdge i)
  | .launch => bodyR (keyName j) p .launch
  | .shear l k => "shear[fup," ++ ("c43-r1-" ++ bodyR (keyName j) p l) ++ "," ++ toString k ++ "]"
  | .missing => "<missing-crossing>"

/-- **A FUP label's spelling after its namespace.**  (FAN's launch keeps the FAN namespace and is
not a tail; its arm is never read.) -/
def tailT : FupLab → String
  | .pass j (.inl (.rdr p _ l)) => tailLL j p false l
  | .pass j (.inl (.prv p _ b l)) => tailLL j p b l
  | .pass j (.inr (p, _, l)) => tailLR j p l
  | .fan p => fanBody 0 p
  | .fanLn p => fanLnBody p

/-- The tail of a family member. -/
def spellFam (f : Fam) : String := tailT (toLab f)

section Peel

end Peel

end Tile.Construction.Passes.Fup.G4SpellInj



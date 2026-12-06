-- Prove2me | Definitions.hex_5d.hex_0e.Def_Tile_Construction_Labels_CDprimeString_grp
-- name    : Tile_Construction_Labels_CDprimeString_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:05:36.780791+00:00
-- url     : https://prove2.me/theorems/5d0e2d8e-ef6c-4370-8f2d-2d535c272395
-- title:
--   Labels.CDprimeString and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Labels.SourceSpell`, `Tile.Construction.Labels.CDprime`, `Tile.Construction.Labels.CDprimeSourceSpell`, `Tile.Construction.Labels.LegSource`, `Tile.Construction.Labels.CDprimeString`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/SourceSpell.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/CDprime.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/CDprimeSourceSpell.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LegSource.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/CDprimeString.lean

import Definitions.hex_68.hex_67.Def_Tile_Construction_Frames_FrozenBgateSides_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.String.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.Char.Basic
import Init.Data.List.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Mathlib.Data.List.Basic

-- source: Tile.Construction.Labels.SourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceSpell

/-- Source parity, with the letters used in finite glue labels. -/
inductive Parity where
  | e | o
  deriving DecidableEq, Repr

def Parity.text : Parity → String
  | .e => "e"
  | .o => "o"

/-- Singleton tuple arguments actually passed to `walker.chain` by the
return, CDPRIME, and race source constructors. -/
inductive ChainFamily where
  | start | ain | acont | astop | bin | bcont | bstop | c | dcont | dstop
  deriving DecidableEq, Repr

/-- Python's rendering of the source's closed set of singleton tuples.
These quotes and the trailing comma distinguish a tuple from a direct
argument such as `D` in `ret[D,entry]`. -/
def ChainFamily.tupleText : ChainFamily → String
  | .start => "('start',)"
  | .ain => "('Ain',)"
  | .acont => "('Acont',)"
  | .astop => "('Astop',)"
  | .bin => "('Bin',)"
  | .bcont => "('Bcont',)"
  | .bstop => "('Bstop',)"
  | .c => "('C',)"
  | .dcont => "('Dcont',)"
  | .dstop => "('Dstop',)"

/-- `c3_row_repair.lab`: bracketed, comma-separated source arguments. -/
def lab (family : String) (args : List String) : String :=
  family ++ "[" ++ String.intercalate "," args ++ "]"

/-- The restart namespace wrapper around `lab`. -/
def rlab (family : String) (args : List String) : String :=
  lab ("c43-r1-" ++ family) args

/-- A walker chain edge; its first argument is a singleton Python tuple. -/
def chain (family : ChainFamily) (k : Nat) : String :=
  rlab "ret" [family.tupleText, toString k]

/-- `pfx.py` driver transport. A rooted label receives the driver after
`c43-r1-`; an unrooted label receives it at the front. Facewise handling of
blank glues and interface overrides remains with the source constructor. -/
def pfx (driver base : String) : String :=
  if base.startsWith "c43-r1-" then
    "c43-r1-" ++ driver ++ ":" ++ String.ofList (base.toList.drop 7)
  else driver ++ ":" ++ base

/-- Explicit source suffix operation, used for route keys and side tags. -/
def suffix (base tag : String) : String := base ++ tag

/-- RACE and repaired RET source-side label suffix. -/
def side (base : String) (j : Fin 4) : String :=
  suffix base ("#side" ++ toString j.val)

/-- The FUP route's source-side namespace. The FAN handoff is an explicit
role so it keeps the FAN namespace at the final pass. -/
inductive HandoffFamily where
  | fup | fan
  deriving DecidableEq, Repr

/-- The outer frozen-frame label suffix; frame zero leaves its source label
untagged. Direction rotation is supplied separately by `Tile.Construction.Frames.Frozen.tile`. -/
def frame (base : String) (j : Fin 4) : String :=
  suffix base (if j.val = 0 then "" else "@F" ++ toString j.val)

end Tile.Construction.Labels.SourceSpell



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

abbrev xp : Direction 3 := ⟨0, .positive⟩

abbrev xm : Direction 3 := ⟨0, .negative⟩

abbrev yp : Direction 3 := ⟨1, .positive⟩

abbrev ym : Direction 3 := ⟨1, .negative⟩

abbrev zp : Direction 3 := ⟨2, .positive⟩

abbrev zm : Direction 3 := ⟨2, .negative⟩

/-- The source calls: C′ path, fork, continuation path and singleton stop. -/
inductive Role where
  | c (i : Fin 13) | fork | cont (i : Fin 35) | stop
  deriving DecidableEq, Fintype

/-- Source edge names and the five shared interfaces. -/
inductive Port where
  | konn | cEdge (i : Fin 12) | dEntry | dCont | dStop
  | contEdge (i : Fin 34) | dGate
  deriving DecidableEq, Fintype

/-- Forward steps at C′ bends, with vertical straight runs elsewhere. -/
def cStep (i : Fin 12) : Direction 3 :=
  if i.val = 4 ∨ i.val = 7 then zp
  else if i.val = 9 ∨ i.val = 11 then xp else yp

/-- The two continuation bends separate the long negative-x runs. -/
def contStep (i : Fin 34) : Direction 3 :=
  if i.val = 31 then yp else if i.val = 32 then zp else xm

/-- The source's tuple argument is preserved literally by Python's spelling. -/
def spell : Port → String
  | .konn => "c43-r1-RET:ret[konn]"
  | .cEdge i => "c43-r1-RET:ret[('C',)," ++ toString i.val ++ "]"
  | .dEntry => "c43-r1-RET:ret[D,entry]"
  | .dCont => "c43-r1-RET:ret[D,cont]"
  | .dStop => "c43-r1-RET:ret[D,stop]"
  | .contEdge i => "c43-r1-RET:ret[('Dcont',)," ++ toString i.val ++ "]"
  | .dGate => "c43-r1-RET:ret[D,gate]"

/-- Incoming face/port at a serial cell, reversing the preceding edge. -/
def incoming {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (first : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val = 0 then first
  else let e : Fin n := ⟨i.val - 1, by omega⟩
       ((step e).opposite, edge e)

/-- Outgoing face/port at a serial cell, or the final interface. -/
def outgoing {n : ℕ} (step : Fin n → Direction 3) (edge : Fin n → Port)
    (last : Direction 3 × Port) (i : Fin (n + 1)) : Direction 3 × Port :=
  if h : i.val < n then (step ⟨i.val, h⟩, edge ⟨i.val, h⟩) else last

/-- A serial cell exposes its incoming and outgoing ports only. -/
def serial (a b : Direction 3 × Port) : PhysicalTile 3 Port :=
  fun d => if d = a.1 then some a.2 else if d = b.1 then some b.2 else none

/-- Exact serial, fork and singleton-stop source face equations. -/
def sourceFaces : Role → PhysicalTile 3 Port
  | .c i => serial (incoming cStep Port.cEdge (xp, .konn) i)
      (outgoing cStep Port.cEdge (ym, .dEntry) i)
  | .cont i => serial (incoming contStep Port.contEdge (zp, .dCont) i)
      (outgoing contStep Port.contEdge (ym, .dEntry) i)
  | .fork => fun d => if d = yp then some .dEntry
      else if d = zm then some .dCont else if d = ym then some .dStop else none
  | .stop => serial (yp, .dStop) (ym, .dGate)

/-- Independent direction grammar by semantic port, not by stock membership. -/
def PortFace (d : Direction 3) : Port → Prop
  | .konn => d = xp
  | .cEdge e => d = cStep e ∨ d = (cStep e).opposite
  | .dEntry => d = yp ∨ d = ym
  | .dCont => d = zm ∨ d = zp
  | .dStop => d = ym ∨ d = yp
  | .contEdge e => d = contStep e ∨ d = (contStep e).opposite
  | .dGate => d = ym

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- Render source ports using the common return namespace and driver wrapper.
Chain edges retain their singleton-tuple argument; fork interfaces use direct
arguments, as in the source generator audited in the source analysis. -/
def spell : Port → String
  | .konn => Tile.Construction.Labels.SourceSpell.pfx "RET"
              (Tile.Construction.Labels.SourceSpell.rlab "ret" ["konn"])
  | .cEdge i => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.chain .c i.val)
  | .dEntry => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "entry"])
  | .dCont => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "cont"])
  | .dStop => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "stop"])
  | .contEdge i => Tile.Construction.Labels.SourceSpell.pfx "RET"
                      (Tile.Construction.Labels.SourceSpell.chain .dcont i.val)
  | .dGate => Tile.Construction.Labels.SourceSpell.pfx "RET"
                  (Tile.Construction.Labels.SourceSpell.rlab "ret" ["D", "gate"])

/-- Direction-sensitive grammar from semantic ports, independent of family
membership. In particular KONN is an xp input and the gate is an ym output. -/
def baseAllows (d : Direction 3) (s : String) : Prop :=
  ∃ p : Port, PortFace d p ∧ spell p = s

/-- Frame-zero CDPRIME generated by C-chain, continuation, fork, and stop roles.
The existing structural face constructor supplies geometry and typed ports. -/
def stringFamily : Tile.Construction.Family.Family String where
  Index := Role
  gen r d := (sourceFaces r d).map spell

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

inductive Label where
  | support | flow (final : Bool) | branch (bit : Bool) | arm (bit : Bool)
  | join (bit : Bool) | done (bit : Bool) | predecessor
  deriving DecidableEq

def bitText : Bool → String | false => "0" | true => "1"

def spell : Label → String
  | .support => "c43-word-seed-support"
  | .flow false => "c43-word-flow[continue]"
  | .flow true => "c43-word-flow[final]"
  | .branch b => "c43-word-branch[" ++ bitText b ++ "]"
  | .arm b => "c43-word-arm[" ++ bitText b ++ "]"
  | .join b => "c43-word-join[" ++ bitText b ++ "]"
  | .done b => "c43-word-done[" ++ bitText b ++ "]"
  | .predecessor => "c43-word-gate[predecessor]"

inductive Role where
  | support (mask : Fin 63)
  | root | fork | take (bit : Bool) | east (bit : Bool)
  | join (bit : Bool) | done (bit : Bool) | completion

/-- Source direction order is xm,xp,ym,yp,zm,zp. -/
def supportFace (mask : Fin 63) (shift : Nat) : Option Label :=
  if ((mask.val + 1) / 2^shift) % 2 = 1 then some .support else none

def typedFaces : Role → Option Label × Option Label × Option Label ×
    Option Label × Option Label × Option Label
  | .support m => (supportFace m 5,supportFace m 4,supportFace m 3,
      supportFace m 2,supportFace m 1,supportFace m 0)
  | .root => (none,some (.flow false),none,some (.flow true),some .support,none)
  | .fork => (some (.flow false),none,some (.branch false),some (.branch true),none,none)
  | .take false => (none,some (.arm false),none,some (.branch false),none,none)
  | .take true => (none,some (.arm true),some (.branch true),none,none,none)
  | .east false => (some (.arm false),none,none,some (.join false),none,none)
  | .east true => (some (.arm true),none,some (.join true),none,none,none)
  | .join false => (none,some (.done false),some (.join false),none,none,none)
  | .join true => (none,some (.done true),none,some (.join true),none,none)
  | .done b => (some (.done b),some (.flow false),none,some (.flow true),none,none)
  | .completion => (none,some .predecessor,some (.flow true),none,none,none)

def tile (r : Role) : PhysicalTile 3 String :=
  let f := typedFaces r
  Tile.Construction.Family.FamiliesSmall.mk (f.1.map spell) (f.2.1.map spell) (f.2.2.1.map spell)
    (f.2.2.2.1.map spell) (f.2.2.2.2.1.map spell) (f.2.2.2.2.2.map spell)

def roles : List Role :=
  (List.ofFn Role.support) ++ [.root,.fork,.take false,.take true,.east false,.east true,
    .join false,.join true,.done false,.done true,.completion]

def keys : List (PhysicalTile 3 String) := roles.map tile

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Labels.CDprimeString
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- The installed frame-zero family uses C-chain, fork, continuation, and stop
roles. Its definition contains no generated stock indices or codebook. -/
def base : Tile.Construction.Family.Family String :=
    Tile.Construction.Labels.CDprimeSourceSpell.stringFamily

/-- Every frame is constructed directly from the String frame-zero source. -/
def family (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j base

end Tile.Construction.Labels.CDprimeString



end



-- Prove2me | Definitions.hex_f9.hex_67.Def_Tile_Construction_Race_Race55SourcePorts
-- name    : Tile_Construction_Race_Race55SourcePorts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:08:22.339167+00:00
-- url     : https://prove2.me/theorems/f9675dfc-5b4a-4f51-a2d7-34670d6ff099
-- title:
--   Tile.Construction.Race.Race55SourcePorts
-- statement:
--   Source-primary RACE55 roles and ports, reconstructed in the transport plan.
--
--   Definition layer of module `Tile.Construction.Race.Race55SourcePorts` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Race/Race55SourcePorts.lean

import Definitions.hex_0f.hex_1a.Def_Tile_Construction_Prefix_Return_grp
import Definitions.hex_5d.hex_0e.Def_Tile_Construction_Labels_CDprimeString_grp
import Init.Core
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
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
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Race.Race55Source

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def xp : Direction 3 := ⟨0, .positive⟩

def xm : Direction 3 := ⟨0, .negative⟩

def yp : Direction 3 := ⟨1, .positive⟩

def ym : Direction 3 := ⟨1, .negative⟩

def zp : Direction 3 := ⟨2, .positive⟩

def zm : Direction 3 := ⟨2, .negative⟩

inductive Role where
  | fork (parity : Bool) | apex (parity : Bool) (k : Fin 55)
  | claim | start (k : Fin 92) | ain0
  deriving DecidableEq, Fintype

inductive BaseLabel where
  | guideFork (parity : Bool) | resetTerminal (parity : Bool)
  | launchNorth (parity : Bool) | apexEdge (parity : Bool) (k : Fin 54)
  | centre | climb | startEdge (k : Fin 91) | aEntry | ainEdge0
  deriving DecidableEq, Fintype

/-- Incoming/outgoing directions of the two serial geometric routes. -/
def aIn (k : Fin 55) : Direction 3 :=
  if k.val = 0 then ym else if k.val ≤ 18 then xm else ym

def aOut (k : Fin 55) : Direction 3 := if k.val < 18 then xp else yp

def sIn (k : Fin 92) : Direction 3 :=
  if k.val < 12 then zm else if k.val ≤ 42 then yp else xp

def sOut (k : Fin 92) : Direction 3 :=
  if k.val < 11 then zp else if k.val < 42 then ym else xm

def aInLabel (p : Bool) (k : Fin 55) : BaseLabel :=
  if h : k.val = 0 then .resetTerminal p
  else .apexEdge p ⟨k.val - 1, by omega⟩

def aOutLabel (p : Bool) (k : Fin 55) : BaseLabel :=
  if h : k.val = 54 then .centre else .apexEdge p ⟨k.val, by omega⟩

def sInLabel (k : Fin 92) : BaseLabel :=
  if h : k.val = 0 then .climb else .startEdge ⟨k.val - 1, by omega⟩

def sOutLabel (k : Fin 92) : BaseLabel :=
  if h : k.val = 91 then .aEntry else .startEdge ⟨k.val, by omega⟩

/-- Independent source port relation, indexed by semantic role and direction. -/
inductive Port : Role → Direction 3 → BaseLabel → Prop where
  | forkGuide (p) : Port (.fork p) xm (.guideFork p)
  | forkReset (p) : Port (.fork p) yp (.resetTerminal p)
  | forkLaunch (p) : Port (.fork p) zp (.launchNorth p)
  | apexIn (p k) : Port (.apex p k) (aIn k) (aInLabel p k)
  | apexOut (p k) : Port (.apex p k) (aOut k) (aOutLabel p k)
  | claimIn : Port .claim ym .centre
  | claimOut : Port .claim zp .climb
  | startIn (k) : Port (.start k) (sIn k) (sInLabel k)
  | startOut (k) : Port (.start k) (sOut k) (sOutLabel k)
  | ainIn : Port .ain0 xp .aEntry
  | ainOut : Port .ain0 xm .ainEdge0

/-- Serial route tile; the geometry proves the two directions distinct. -/
def serial (di do_ : Direction 3) (li lo : BaseLabel) : PhysicalTile 3 BaseLabel :=
  fun d => if d = di then some li else if d = do_ then some lo else none

def nativeTile : Role → PhysicalTile 3 BaseLabel
  | .fork p => fun d => if d = xm then some (.guideFork p)
      else if d = yp then some (.resetTerminal p)
      else if d = zp then some (.launchNorth p) else none
  | .apex p k => serial (aIn k) (aOut k) (aInLabel p k) (aOutLabel p k)
  | .claim => serial ym zp .centre .climb
  | .start k => serial (sIn k) (sOut k) (sInLabel k) (sOutLabel k)
  | .ain0 => serial xp xm .aEntry .ainEdge0

def parityName (p : Bool) : String := if p then "o" else "e"

/-- Direct constructor spellings, retaining singleton tuple syntax from walker.chain. -/
def baseSpell : BaseLabel → String
  | .guideFork p => Tile.Construction.Labels.SourceSpell.rlab "guide-fork"
      [parityName p, Tile.Construction.Prefix.ProbeState.sourceName (.done true)]
  | .resetTerminal p => Tile.Construction.Labels.SourceSpell.rlab "reset-start"
                          [parityName p, "terminal"]
  | .launchNorth p => Tile.Construction.Labels.SourceSpell.rlab "north"
      ["north17[base,lo[" ++ parityName p ++ "," ++ parityName p ++ ":k" ++
        Tile.Construction.Prefix.ProbeState.sourceName (.done true) ++ ",3]]"]
  | .apexEdge p k => Tile.Construction.Labels.SourceSpell.rlab "edge"
      ["R5-apex39", parityName p, toString k.val]
  | .centre => Tile.Construction.Labels.SourceSpell.rlab "R5-centre-port" []
  | .climb => Tile.Construction.Labels.SourceSpell.rlab "win-climb" ["in"]
  | .startEdge k => Tile.Construction.Labels.SourceSpell.chain .start k.val
  | .aEntry => Tile.Construction.Labels.SourceSpell.rlab "ret" ["A", "entry"]
  | .ainEdge0 => Tile.Construction.Labels.SourceSpell.chain .ain 0

abbrev Index := Fin 4 × Role

abbrev Label := Fin 4 × BaseLabel

abbrev rot (j : Fin 4) : Direction 3 ≃ Direction 3 :=
  Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)

def typedTile (i : Index) : PhysicalTile 3 Label :=
  fun d => (nativeTile i.2 ((rot i.1).symm d)).map (fun g => (i.1,g))

def typedFamily : Tile.Construction.Family.Family Label where
  Index := Index
  gen := typedTile

def spell (g : Label) : String := Tile.Construction.Labels.SourceSpell.side (baseSpell g.2) g.1

def stringFamily : Tile.Construction.Family.Family String := typedFamily.lift spell

/-- Source-owned claim tile for the installed inventory/decoder route. This is
not an identification with the legacy numeric race system's claim row. -/
def claimTile (side : Fin 4) : PhysicalTile 3 String :=
  stringFamily.gen (side, .claim)

/-- Direction-sensitive role language, independent of stock or fibre membership. -/
def TypedAllows (d : Direction 3) (g : Label) : Prop :=
  ∃ r, Port r ((rot g.1).symm d) g.2

def allows0 (d : Direction 3) (s : String) : Prop :=
  ∃ g, TypedAllows d g ∧ spell g = s

def allows (j : Fin 4) (d : Direction 3) (s : String) : Prop :=
  ∃ g, TypedAllows ((rot j).symm d) g ∧ Tile.Construction.Frames.Frozen.label j (spell g) = s

end Tile.Construction.Race.Race55Source



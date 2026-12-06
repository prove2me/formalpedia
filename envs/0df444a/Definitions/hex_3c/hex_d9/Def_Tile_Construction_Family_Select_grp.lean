-- Prove2me | Definitions.hex_3c.hex_d9.Def_Tile_Construction_Family_Select_grp
-- name    : Tile_Construction_Family_Select_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:02:14.938801+00:00
-- url     : https://prove2.me/theorems/3cd92cfc-ecb4-4c98-97e5-454440a4506d
-- title:
--   Family.Select and 4 more modules
-- statement:
--   Definition layer of 5 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Family.F0DelayTagged`, `Tile.Construction.Family.F0Tdn`, `Tile.Construction.Family.F0Four`, `Tile.Construction.Family.F0`, `Tile.Construction.Family.Select`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/F0DelayTagged.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/F0Tdn.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/F0Four.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/F0.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Select.lean

import Definitions.hex_19.hex_71.Def_Tile_ATAM_QuarterTurn
import Definitions.hex_be.hex_cf.Def_Tile_Construction_Passes_Fup_Base_grp
import Definitions.hex_95.hex_37.Def_Tile_Construction_Passes_Cbp_Elbow
import Definitions.hex_39.hex_4c.Def_Tile_Construction_Passes_Delay_Spelling
import Definitions.hex_93.hex_db.Def_Tile_Construction_Travel_TrvFamily
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.BitVec.Basic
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Std.Data.String.ToNat
import Mathlib.Computability.Primrec.List

-- source: Tile.Construction.Family.F0DelayTagged
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0DelayTagged

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Control

abbrev FGlue := String × Fin 4

/-- Source frame-tag serialization, with frame zero untagged. -/
def render (g : FGlue) : String :=
  if g.2.val = 0 then g.1 else g.1 ++ "@F" ++ toString g.2.val

/-- The TRAVEL launch spelling before its source `@F1` tag. -/
def gateBase (μ : Mode) (p : Parity) : String :=
  "c43-r1-north[north17[base,lo[" ++
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ "," ++
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++ ":kTRV.H" ++
    Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ ++ ",3]]]"

/-- A DELAY gate is identified by its mode and launch parity. -/
abbrev GateKey := Mode × Parity

/-- The source gate glue carries the frame-one tag. -/
def gateTagged (k : GateKey) : FGlue :=
  (gateBase k.1 k.2, 1)

/-- Factor the existing source spelling without parsing a String suffix. -/
def taggedSpell : Label → FGlue
  | .gate μ p => (gateBase μ p, 1)
  | g => (Tile.Construction.Passes.Delay.Spelling.spell g, 0)

/-- The existing structural DELAY inventory, lifted into the frame alphabet. -/
def dlyTagged : Family FGlue :=
  Tile.Construction.Passes.Delay.Inventory.delayFamily.lift taggedSpell

end Tile.Construction.Family.F0DelayTagged



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- The source-native station, guide, fork and route physical-role image. -/
@[irreducible] def componentFamily : Family String :=
  ((shearedStationFamily.union guideFamily).union forkFamily).union shearedRouteFamily

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.F0Four
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Four

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

def trvTagged : Family FGlue :=
  plainTagged Tile.Construction.Travel.TrvFamily.trvFamily

def dlyTagged : Family FGlue :=
  Tile.Construction.Family.F0DelayTagged.dlyTagged

def lftTagged : Family FGlue :=
  plainTagged Tile.Construction.Passes.Lift.CopyFamily.lftFamily

def tdmTagged : Family FGlue :=
  plainTagged Tile.Construction.Passes.Tdm.PassFamily.componentFamily

/-- Structural F0 without the still-open TDN component. -/
def family : Family FGlue :=
  ((trvTagged.union dlyTagged).union lftTagged).union tdmTagged

end Tile.Construction.Family.F0Four



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

def tdnTagged : Family FGlue :=
  plainTagged Tile.Construction.Family.F0Tdn.componentFamily

/-- All five structural components in the common frame-zero alphabet. -/
def taggedFamily : Family FGlue :=
  Tile.Construction.Family.F0Four.family.union tdnTagged

/-- The original catalog frame, before the odd-side runtime extension. -/
def baseFamily (j : Fin 4) : Family String :=
  (taggedFamily.frame (FrameAction.standard String) j).lift render

/-- The standard frame-`j` image of a frame-0 source tile: turned by `ρ^j`, every label
tagged `j`.  (Formerly the inverse turn with an unchanged tag; corrected by the seed
odd-branch repair.) -/
def seedRuntimeImage (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  Tile.ATAM.GlueLift.liftTile (fun l => render (l, j))
    (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow j.val) t)

/-- **The installed F family of frame `j`**: the standard frame image of the five
structural components, on every frame (the odd-frame extension is dropped). -/
def family (j : Fin 4) : Family String := baseFamily j

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.Family.Select
section

set_option autoImplicit false

namespace Tile.Construction.Family.Select

open Tile.ATAM Tile.Construction.Select.Select

/-- The source data selected by the four sides. -/
def evenData : Fin 4 → Data
  | 0 => BF.data
  | 1 => BF1e.data
  | 2 => BF2e.data
  | 3 => BF3e.data

def oddData : Fin 4 → Data
  | 0 => BF0o.data
  | 1 => BF1o.data
  | 2 => BF2o.data
  | 3 => BF3o.data

/-- Retained station and elbow stock, spelled by the existing source renderer. -/
def stationStringFamily (d : Fin 4) : Family String :=
  (Tile.Construction.Passes.Cbp.Elbow.cbp d).lift (Tile.Construction.Family.SelectSpelling.spell d)

/-- Source-spelled stations together with the structural keyed-return supplement. -/
def stringFamily (d : Fin 4) : Family String :=
  (stationStringFamily d).union
    (Tile.Construction.Family.SelectKeyedRoute.stringFamily d)

/-- The recipe-framed structural SELECT/BF family over string labels. -/
def physicalFamily (d : Fin 4) : Family String :=
  Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex d)
      (stringFamily d)

/-- Physical stock is the fixed-frame image of the source String union. -/
theorem stock_physicalFamily (d : Fin 4) :
    (physicalFamily d).stock =
      (stringFamily d).stock.image
        (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            d)) :=
  Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Family.Select



end



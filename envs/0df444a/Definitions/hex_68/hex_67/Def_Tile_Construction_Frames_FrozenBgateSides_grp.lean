-- Prove2me | Definitions.hex_68.hex_67.Def_Tile_Construction_Frames_FrozenBgateSides_grp
-- name    : Tile_Construction_Frames_FrozenBgateSides_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:58:07.029588+00:00
-- url     : https://prove2.me/theorems/686773c6-e4c9-4cbb-952b-258809076d5b
-- title:
--   Frames.FrozenBgateSides and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Frames.Frozen`, `Tile.Construction.Frames.FrozenBgate`, `Tile.Construction.Frames.FrozenBgateSides`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Frames/Frozen.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Frames/FrozenBgate.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Frames/FrozenBgateSides.lean

import Definitions.hex_d3.hex_70.Def_Tile_Construction_Family_FamiliesSmall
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Mathlib.Data.List.Basic

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def suffix (j : Fin 4) : String :=
  if j.val = 0 then "" else "@F" ++ toString j.val

def label (j : Fin 4) (s : String) : String := s ++ suffix j

@[simp] theorem label_zero (s : String) : label (0 : Fin 4) s = s := by
  simp [label, suffix]

theorem label_injective (j : Fin 4) : Function.Injective (label j) := by
  intro a b h
  exact (String.append_left_inj (suffix j)).mp (by simpa [label] using h)

/-- Source-frame-0 face rotation and fixed-frame String suffixing. -/
def tile (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  fun d => (t ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow j.val)).symm d)).map (label j)

@[simp] theorem tile_apply (j : Fin 4) (t : PhysicalTile 3 String)
    (d : Direction 3) :
    tile j t d =
      (t ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm d)).map (label j) := rfl

/-- The `j`-th physical family, always imaged directly from the original F0. -/
def family (j : Fin 4) (F : Tile.Construction.Family.Family String) :
    Tile.Construction.Family.Family String :=
  F.map (tile j)

theorem stock_family (j : Fin 4) (F : Tile.Construction.Family.Family String) :
    (family j F).stock = F.stock.image (tile j) :=
  Tile.Construction.Family.Family.stock_map _ _

@[simp] theorem tile_zero (t : PhysicalTile 3 String) :
    tile (0 : Fin 4) t = t := by
  have hlabel : label (0 : Fin 4) = id := by
    funext s
    exact label_zero s
  funext d
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;>
    simp [tile, hlabel, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Family.FrameAction.dirPerm,
      QuarterTurn.inverse, QuarterTurn.rotateDirection,
      QuarterTurn.rotateAxis, QuarterTurn.rotateSign]

@[simp] theorem stock_family_zero (F : Tile.Construction.Family.Family String) :
    (family (0 : Fin 4) F).stock = F.stock := by
  rw [stock_family]
  have h : tile (0 : Fin 4) = id := by
    funext t
    exact tile_zero t
  rw [h, Finset.image_id]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Frames.FrozenBgate
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

def bfIndex (j : Fin 4) : Nat := (4 - j.val) % 4

def bfLaunch (j : Fin 4) : String :=
  "c43-r1-BF" ++ toString (bfIndex j) ++
    ":north[north17[base,lo[e,e:kH.sel,3]]]"

/-- Untagged source gate with the launch selected for the target frame. -/
def sourceKey (j : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Family.FamiliesSmall.mk none none none
    (some "c43-r1-RET:ret[D,gate]") none (some (bfLaunch j))

/-- The one physical key of BGATE_Fj. -/
def frameKey (j : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile j (sourceKey j)

/-- The frozen BGATE family value for each target frame. -/
def family (j : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family j (Tile.Construction.Family.Family.ofList [sourceKey j])

end Tile.Construction.Frames.FrozenBgate



end

-- source: Tile.Construction.Frames.FrozenBgateSides
section

set_option autoImplicit false

namespace Tile.Construction.Frames.FrozenBgateSides

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (yp zp)

def totalFrame (side outer : Fin 4) : Fin 4 :=
  ⟨(side.val + outer.val) % 4, Nat.mod_lt _ (by decide)⟩

def inputDir (side outer : Fin 4) : Direction 3 :=
  (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
      (totalFrame side outer).val)) yp

def inputLabel (side outer : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label outer
    ("c43-r1-ret[D,gate]#side" ++ toString side.val)

/-- Replace exactly the rotated input face of the existing total-frame gate. -/
def key (side outer : Fin 4) : PhysicalTile 3 String :=
  fun d => if d = inputDir side outer then some (inputLabel side outer)
    else Tile.Construction.Frames.FrozenBgate.frameKey (totalFrame side outer) d

def family (side outer : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList [key side outer]

end Tile.Construction.Frames.FrozenBgateSides



end



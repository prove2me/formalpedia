-- Prove2me | Definitions.hex_09.hex_d8.Def_Tile_Construction_Family_SeedFrozenRoots_grp
-- name    : Tile_Construction_Family_SeedFrozenRoots_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:36:47.114955+00:00
-- url     : https://prove2.me/theorems/09d8a313-cd83-467c-8a30-b41286acd75b
-- title:
--   Family.SeedFrozenRoots and 5 more modules
-- statement:
--   Definition layer of 6 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Family.Inventory`, `Tile.Construction.Family.OriginERetCDData`, `Tile.Construction.Family.Frames`, `Tile.Construction.Family.Seed`, `Tile.Construction.Family.F0TaggedCore`, `Tile.Construction.Family.SeedFrozenRoots`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Inventory.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginERetCDData.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Frames.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Seed.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/F0TaggedCore.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/SeedFrozenRoots.lean

import Definitions.hex_c5.hex_5a.Def_Tile_ATAM_GlueLift
import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
import Definitions.hex_d8.hex_1f.Def_Tile_Checker_TreeStock
import Definitions.hex_c7.hex_51.Def_Tile_Construction_Native_RotationEquivariance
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic.DeriveFintype

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

/-- **A tile family**: a finite index type and an explicit generator.  Two indices
may generate the same physical tile (the recipe shares tiles between families and
between frames); the family's stock is the image, so such duplicates are one aTAM
type. -/
structure Family (Label : Type) where
  /-- The finite control data of the family. -/
  Index : Type
  [fintype : Fintype Index]
  /-- The six faces of the tile with index `i`. -/
  gen : Index → PhysicalTile 3 Label

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

/-- The physical stock of a family: the image of its generator. -/
def stock (F : Family Label) : Finset (PhysicalTile 3 Label) :=
  Finset.univ.image F.gen

theorem mem_stock {F : Family Label} {t : PhysicalTile 3 Label} :
    t ∈ F.stock ↔ ∃ i, F.gen i = t := by
  simp [stock]

/-- **The face fibre** of a family: its tiles showing the port `p` on the face `e`. -/
def fibre (F : Family Label) (e : Direction 3) (p : GluePort Label) :
    Finset (PhysicalTile 3 Label) :=
  F.stock.filter fun t => t e = p

/-- A certified table stock as a leaf family, indexed by its own elements. -/
def ofFinset (T : Finset (PhysicalTile 3 Label)) : Family Label where
  Index := {t // t ∈ T}
  fintype := Finset.fintypeCoeSort T
  gen := Subtype.val

/-- A literal list of tiles (replacement keys, gate keys) as a family. -/
def ofList (l : List (PhysicalTile 3 Label)) : Family Label :=
  ofFinset l.toFinset

/-- Transform every tile of a family by a tile map `φ` (rotation, relabelling, tag). -/
def map {Label' : Type} (φ : PhysicalTile 3 Label → PhysicalTile 3 Label')
    (F : Family Label) : Family Label' where
  Index := F.Index
  gen := φ ∘ F.gen

set_option backward.isDefEq.respectTransparency false in
theorem stock_map {Label' : Type} [DecidableEq Label']
    (φ : PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    (F.map φ).stock = F.stock.image φ := by
  ext t
  simp only [stock, map, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨i, hi⟩ => ⟨F.gen i, ⟨i, rfl⟩, hi⟩, fun ⟨s, ⟨i, hi⟩, hs⟩ => ⟨i, by rw [hi, hs]⟩⟩

/-- Embed a family into a larger alphabet along a label map. -/
def lift {Label₀ : Type} (ι : Label₀ → Label) (F : Family Label₀) : Family Label :=
  F.map (GlueLift.liftTile ι)

/-- Exclude indices: the family keeps the indices satisfying `p`. -/
def restrict (F : Family Label) (p : F.Index → Prop) [DecidablePred p] : Family Label where
  Index := {i // p i}
  gen := F.gen ∘ Subtype.val

theorem mem_stock_restrict {F : Family Label} {p : F.Index → Prop} [DecidablePred p]
    {t : PhysicalTile 3 Label} :
    t ∈ (F.restrict p).stock ↔ ∃ i, p i ∧ F.gen i = t := by
  rw [mem_stock]
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨(⟨i, hi⟩ : {i // p i}), h⟩

/-- The product with a finite parameter (the four frames, the two parities, the
origin variants): index `P × F.Index`, tile `φ a (F.gen i)`. -/
def product {Label' : Type} (P : Type) [Fintype P]
    (φ : P → PhysicalTile 3 Label → PhysicalTile 3 Label') (F : Family Label) :
    Family Label' where
  Index := P × F.Index
  gen := fun ai => φ ai.1 (F.gen ai.2)

/-- The union of two families. -/
def union (F G : Family Label) : Family Label where
  Index := F.Index ⊕ G.Index
  gen := Sum.elim F.gen G.gen

set_option backward.isDefEq.respectTransparency false in
theorem stock_union (F G : Family Label) : (F.union G).stock = F.stock ∪ G.stock := by
  ext t
  simp only [stock, union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
    Sum.exists, Sum.elim_inl, Sum.elim_inr, iff_self]

end Family

/-- **An inventory**: finitely many named families over one alphabet. -/
structure _root_.Tile.Construction.Family.Inventory (Label : Type) where
  /-- The family names. -/
  Fam : Type
  [fintype : Fintype Fam]
  /-- The family of each name. -/
  family : Fam → Family Label

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

/-- The stock of the inventory: the union of the family stocks. -/
def stock (I : Tile.Construction.Family.Inventory Label) : Finset (PhysicalTile 3 Label) :=
  Finset.univ.biUnion fun f => (I.family f).stock

theorem mem_stock {I : Tile.Construction.Family.Inventory Label} {t : PhysicalTile 3 Label} :
    t ∈ I.stock ↔ ∃ f, t ∈ (I.family f).stock := by
  simp [stock]

theorem mem_stock_iff_gen {I : Tile.Construction.Family.Inventory Label}
    {t : PhysicalTile 3 Label} :
    t ∈ I.stock ↔ ∃ f, ∃ i : (I.family f).Index, (I.family f).gen i = t := by
  simp [stock, Tile.Construction.Family.Family.mem_stock]

/-- The tile platform of an inventory under a glue physics. -/
def platform (I : Tile.Construction.Family.Inventory Label) (glue : GluePhysics Label) :
    TilePlatform 3 Label where
  glue := glue
  tileSet := I.stock

/-- **The face fibre** of the inventory. -/
def fibre (I : Tile.Construction.Family.Inventory Label) (e : Direction 3) (p : GluePort Label) :
    Finset (PhysicalTile 3 Label) :=
  I.stock.filter fun t => t e = p

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.OriginERetCDData
section

namespace Tile.Construction.Family.OriginERetCDData

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

def mk (a b c d e f : GluePort String) : PhysicalTile 3 String := fun q =>
  if q = Tile.Checker.TreeStock.xm then a else if q = Tile.Checker.TreeStock.xp then b else
  if q = Tile.Checker.TreeStock.ym then c else if q = Tile.Checker.TreeStock.yp then d else
  if q = Tile.Checker.TreeStock.zm then e else f

def nativeKeys : List (PhysicalTile 3 String) := [
  mk none none none none (some "c43-r1-RET:ret[('Acont',),32]") (some "c43-r1-RET:ret[('Acont',),33]"),
  mk none none none none (some "c43-r1-RET:ret[('Acont',),33]") (some "c43-r1-RET:ret[('Acont',),34]"),
  mk none none none none (some "c43-r1-RET:ret[('Acont',),34]") (some "c43-r1-RET:ret[('Acont',),35]"),
  mk none none none none (some "c43-r1-RET:ret[('Acont',),35]") (some "c43-r1-RET:ret[('Acont',),36]"),
  mk none none none none (some "c43-r1-RET:ret[('Acont',),36]") (some "c43-r1-RET:ret[('Acont',),37]"),
  mk none none none none (some "c43-r1-RET:ret[('Acont',),37]") (some "c43-r1-RET:ret[('Acont',),38]"),
  mk none none none none (some "c43-r1-RET:ret[('Ain',),2]") (some "c43-r1-RET:ret[('Ain',),1]"),
  mk none none none none (some "c43-r1-RET:ret[('Ain',),3]") (some "c43-r1-RET:ret[('Ain',),2]"),
  mk none none none none (some "c43-r1-RET:ret[('Ain',),4]") (some "c43-r1-RET:ret[('Ain',),3]"),
  mk none none none none (some "c43-r1-RET:ret[('Ain',),5]") (some "c43-r1-RET:ret[('Ain',),4]"),
  mk none none none none (some "c43-r1-RET:ret[('Ain',),6]") (some "c43-r1-RET:ret[('Ain',),5]"),
  mk none none none none (some "c43-r1-RET:ret[('Ain',),7]") (some "c43-r1-RET:ret[('Ain',),6]"),
  mk none none none none (some "c43-r1-RET:ret[('Astop',),10]") (some "c43-r1-RET:ret[('Astop',),11]"),
  mk none none none none (some "c43-r1-RET:ret[('Astop',),6]") (some "c43-r1-RET:ret[('Astop',),7]"),
  mk none none none none (some "c43-r1-RET:ret[('Astop',),7]") (some "c43-r1-RET:ret[('Astop',),8]"),
  mk none none none none (some "c43-r1-RET:ret[('Astop',),8]") (some "c43-r1-RET:ret[('Astop',),9]"),
  mk none none none none (some "c43-r1-RET:ret[('Astop',),9]") (some "c43-r1-RET:ret[('Astop',),10]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),19]") (some "c43-r1-RET:ret[('Bcont',),20]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),20]") (some "c43-r1-RET:ret[('Bcont',),21]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),21]") (some "c43-r1-RET:ret[('Bcont',),22]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),22]") (some "c43-r1-RET:ret[('Bcont',),23]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),23]") (some "c43-r1-RET:ret[('Bcont',),24]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),24]") (some "c43-r1-RET:ret[('Bcont',),25]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),25]") (some "c43-r1-RET:ret[('Bcont',),26]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),26]") (some "c43-r1-RET:ret[('Bcont',),27]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),27]") (some "c43-r1-RET:ret[('Bcont',),28]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),28]") (some "c43-r1-RET:ret[('Bcont',),29]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),29]") (some "c43-r1-RET:ret[('Bcont',),30]"),
  mk none none none none (some "c43-r1-RET:ret[('Bcont',),30]") (some "c43-r1-RET:ret[('Bcont',),31]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),10]") (some "c43-r1-RET:ret[('Bin',),9]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),11]") (some "c43-r1-RET:ret[('Bin',),10]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),12]") (some "c43-r1-RET:ret[('Bin',),11]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),13]") (some "c43-r1-RET:ret[('Bin',),12]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),14]") (some "c43-r1-RET:ret[('Bin',),13]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),15]") (some "c43-r1-RET:ret[('Bin',),14]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),7]") (some "c43-r1-RET:ret[('Bin',),6]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),8]") (some "c43-r1-RET:ret[('Bin',),7]"),
  mk none none none none (some "c43-r1-RET:ret[('Bin',),9]") (some "c43-r1-RET:ret[('Bin',),8]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),19]") (some "c43-r1-RET:ret[('Bstop',),20]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),20]") (some "c43-r1-RET:ret[('Bstop',),21]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),21]") (some "c43-r1-RET:ret[('Bstop',),22]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),22]") (some "c43-r1-RET:ret[('Bstop',),23]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),23]") (some "c43-r1-RET:ret[('Bstop',),24]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),24]") (some "c43-r1-RET:ret[('Bstop',),25]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),25]") (some "c43-r1-RET:ret[('Bstop',),26]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),26]") (some "c43-r1-RET:ret[('Bstop',),27]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),3]") (some "c43-r1-RET:ret[('Bstop',),4]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),4]") (some "c43-r1-RET:ret[('Bstop',),5]"),
  mk none none none none (some "c43-r1-RET:ret[('Bstop',),5]") (some "c43-r1-RET:ret[('Bstop',),6]"),
  mk none none none none (some "c43-r1-RET:ret[Bin,fork-in]") (some "c43-r1-RET:ret[('Bin',),17]"),
  mk none none none (some "c43-r1-RET:ret[('Astop',),5]") none (some "c43-r1-RET:ret[('Astop',),6]"),
  mk none none none (some "c43-r1-RET:ret[('Bcont',),18]") none (some "c43-r1-RET:ret[('Bcont',),19]"),
  mk none none none (some "c43-r1-RET:ret[('Bstop',),18]") none (some "c43-r1-RET:ret[('Bstop',),19]"),
  mk none none none (some "c43-r1-RET:ret[('C',),5]") (some "c43-r1-RET:ret[('C',),4]") none,
  mk none none none (some "c43-r1-RET:ret[('C',),8]") (some "c43-r1-RET:ret[('C',),7]") none,
  mk none none none (some "c43-r1-RET:ret[B,entry]") (some "c43-r1-RET:ret[('Bin',),0]") none,
  mk none none (some "c43-r1-RET:ret[('Astop',),0]") none (some "c43-r1-RET:ret[Ain,stop]") none,
  mk none none (some "c43-r1-RET:ret[('Astop',),3]") (some "c43-r1-RET:ret[('Astop',),2]") none none,
  mk none none (some "c43-r1-RET:ret[('Astop',),4]") (some "c43-r1-RET:ret[('Astop',),3]") none none,
  mk none none (some "c43-r1-RET:ret[('Astop',),5]") (some "c43-r1-RET:ret[('Astop',),4]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),0]") (some "c43-r1-RET:ret[Bin,cont]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),10]") (some "c43-r1-RET:ret[('Bcont',),9]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),11]") (some "c43-r1-RET:ret[('Bcont',),10]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),12]") (some "c43-r1-RET:ret[('Bcont',),11]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),13]") (some "c43-r1-RET:ret[('Bcont',),12]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),14]") (some "c43-r1-RET:ret[('Bcont',),13]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),15]") (some "c43-r1-RET:ret[('Bcont',),14]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),16]") (some "c43-r1-RET:ret[('Bcont',),15]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),17]") (some "c43-r1-RET:ret[('Bcont',),16]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),18]") (some "c43-r1-RET:ret[('Bcont',),17]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),1]") (some "c43-r1-RET:ret[('Bcont',),0]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),2]") (some "c43-r1-RET:ret[('Bcont',),1]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),6]") (some "c43-r1-RET:ret[('Bcont',),5]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),7]") (some "c43-r1-RET:ret[('Bcont',),6]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),8]") (some "c43-r1-RET:ret[('Bcont',),7]") none none,
  mk none none (some "c43-r1-RET:ret[('Bcont',),9]") (some "c43-r1-RET:ret[('Bcont',),8]") none none,
  mk none none (some "c43-r1-RET:ret[('Bin',),4]") (some "c43-r1-RET:ret[('Bin',),5]") none none,
  mk none none (some "c43-r1-RET:ret[('Bin',),5]") none (some "c43-r1-RET:ret[('Bin',),6]") none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),10]") (some "c43-r1-RET:ret[('Bstop',),9]") none none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),11]") (some "c43-r1-RET:ret[('Bstop',),10]") none none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),14]") (some "c43-r1-RET:ret[('Bstop',),13]") none none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),15]") (some "c43-r1-RET:ret[('Bstop',),14]") none none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),16]") (some "c43-r1-RET:ret[('Bstop',),15]") none none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),17]") (some "c43-r1-RET:ret[('Bstop',),16]") none none,
  mk none none (some "c43-r1-RET:ret[('Bstop',),18]") (some "c43-r1-RET:ret[('Bstop',),17]") none none,
  mk none none (some "c43-r1-RET:ret[('C',),0]") (some "c43-r1-RET:ret[('C',),1]") none none,
  mk none none (some "c43-r1-RET:ret[('C',),1]") (some "c43-r1-RET:ret[('C',),2]") none none,
  mk none none (some "c43-r1-RET:ret[('C',),2]") (some "c43-r1-RET:ret[('C',),3]") none none,
  mk none none (some "c43-r1-RET:ret[('C',),3]") none none (some "c43-r1-RET:ret[('C',),4]"),
  mk none none (some "c43-r1-RET:ret[('C',),5]") (some "c43-r1-RET:ret[('C',),6]") none none,
  mk none none (some "c43-r1-RET:ret[('C',),6]") none none (some "c43-r1-RET:ret[('C',),7]"),
  mk none none (some "c43-r1-RET:ret[('Dcont',),31]") none none (some "c43-r1-RET:ret[('Dcont',),32]"),
  mk none none (some "c43-r1-RET:ret[B,entry]") none (some "c43-r1-RET:ret[('Astop',),11]") none,
  mk none none (some "c43-r1-RET:ret[B,entry]") none (some "c43-r1-RET:ret[('Bcont',),31]") none,
  mk none none (some "c43-r1-RET:ret[D,gate]") (some "c43-r1-RET:ret[D,stop]") none none,
  mk none none (some "c43-r1-RET:ret[D,stop]") (some "c43-r1-RET:ret[D,entry]") (some "c43-r1-RET:ret[D,cont]") none,
  mk none (some "c43-r1-RET:ret[('Acont',),28]") none none none (some "c43-r1-RET:ret[('Acont',),29]"),
  mk none (some "c43-r1-RET:ret[('Acont',),31]") none none none (some "c43-r1-RET:ret[('Acont',),32]"),
  mk none (some "c43-r1-RET:ret[('Ain',),0]") none none (some "c43-r1-RET:ret[('Ain',),1]") none,
  mk none (some "c43-r1-RET:ret[('Astop',),1]") (some "c43-r1-RET:ret[('Astop',),2]") none none none,
  mk none (some "c43-r1-RET:ret[('Bcont',),4]") (some "c43-r1-RET:ret[('Bcont',),5]") none none none,
  mk none (some "c43-r1-RET:ret[('Bin',),16]") none none (some "c43-r1-RET:ret[('Bin',),17]") none,
  mk none (some "c43-r1-RET:ret[('Bin',),1]") none none none (some "c43-r1-RET:ret[('Bin',),0]"),
  mk none (some "c43-r1-RET:ret[('Bstop',),12]") (some "c43-r1-RET:ret[('Bstop',),13]") none none none,
  mk none (some "c43-r1-RET:ret[('Bstop',),1]") (some "c43-r1-RET:ret[('Bstop',),0]") none none none,
  mk none (some "c43-r1-RET:ret[('Bstop',),8]") (some "c43-r1-RET:ret[('Bstop',),9]") none none none,
  mk none (some "c43-r1-RET:ret[('C',),11]") (some "c43-r1-RET:ret[('C',),10]") none none none,
  mk none (some "c43-r1-RET:ret[('C',),9]") (some "c43-r1-RET:ret[('C',),8]") none none none,
  mk none (some "c43-r1-RET:ret[('Dcont',),30]") none (some "c43-r1-RET:ret[('Dcont',),31]") none none,
  mk none (some "c43-r1-RET:ret[('Dcont',),33]") (some "c43-r1-RET:ret[D,entry]") none none none,
  mk none (some "c43-r1-RET:ret[Ain,fork-in]") none none none (some "c43-r1-RET:ret[('Ain',),7]"),
  mk none (some "c43-r1-RET:ret[Bin,stop]") none (some "c43-r1-RET:ret[('Bstop',),0]") none none,
  mk none (some "c43-r1-RET:ret[konn]") none (some "c43-r1-RET:ret[('C',),0]") none none,
  mk (some "c43-r1-RET:ret[('Acont',),0]") none none none none (some "c43-r1-RET:ret[Ain,cont]"),
  mk (some "c43-r1-RET:ret[('Acont',),10]") (some "c43-r1-RET:ret[('Acont',),9]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),11]") (some "c43-r1-RET:ret[('Acont',),10]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),12]") (some "c43-r1-RET:ret[('Acont',),11]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),13]") (some "c43-r1-RET:ret[('Acont',),12]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),14]") (some "c43-r1-RET:ret[('Acont',),13]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),15]") (some "c43-r1-RET:ret[('Acont',),14]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),16]") (some "c43-r1-RET:ret[('Acont',),15]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),17]") (some "c43-r1-RET:ret[('Acont',),16]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),18]") (some "c43-r1-RET:ret[('Acont',),17]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),19]") (some "c43-r1-RET:ret[('Acont',),18]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),1]") (some "c43-r1-RET:ret[('Acont',),0]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),20]") (some "c43-r1-RET:ret[('Acont',),19]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),21]") (some "c43-r1-RET:ret[('Acont',),20]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),22]") (some "c43-r1-RET:ret[('Acont',),21]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),23]") (some "c43-r1-RET:ret[('Acont',),22]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),24]") (some "c43-r1-RET:ret[('Acont',),23]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),25]") (some "c43-r1-RET:ret[('Acont',),24]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),26]") (some "c43-r1-RET:ret[('Acont',),25]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),27]") (some "c43-r1-RET:ret[('Acont',),26]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),28]") (some "c43-r1-RET:ret[('Acont',),27]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),2]") (some "c43-r1-RET:ret[('Acont',),1]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),30]") none none none (some "c43-r1-RET:ret[('Acont',),29]") none,
  mk (some "c43-r1-RET:ret[('Acont',),31]") (some "c43-r1-RET:ret[('Acont',),30]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),3]") (some "c43-r1-RET:ret[('Acont',),2]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),4]") (some "c43-r1-RET:ret[('Acont',),3]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),5]") (some "c43-r1-RET:ret[('Acont',),4]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),6]") (some "c43-r1-RET:ret[('Acont',),5]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),7]") (some "c43-r1-RET:ret[('Acont',),6]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),8]") (some "c43-r1-RET:ret[('Acont',),7]") none none none none,
  mk (some "c43-r1-RET:ret[('Acont',),9]") (some "c43-r1-RET:ret[('Acont',),8]") none none none none,
  mk (some "c43-r1-RET:ret[('Ain',),0]") (some "c43-r1-RET:ret[A,entry]") none none none none,
  mk (some "c43-r1-RET:ret[('Astop',),1]") none none (some "c43-r1-RET:ret[('Astop',),0]") none none,
  mk (some "c43-r1-RET:ret[('Bcont',),3]") none none (some "c43-r1-RET:ret[('Bcont',),2]") none none,
  mk (some "c43-r1-RET:ret[('Bcont',),4]") (some "c43-r1-RET:ret[('Bcont',),3]") none none none none,
  mk (some "c43-r1-RET:ret[('Bin',),16]") none none none none (some "c43-r1-RET:ret[('Bin',),15]"),
  mk (some "c43-r1-RET:ret[('Bin',),1]") (some "c43-r1-RET:ret[('Bin',),2]") none none none none,
  mk (some "c43-r1-RET:ret[('Bin',),2]") (some "c43-r1-RET:ret[('Bin',),3]") none none none none,
  mk (some "c43-r1-RET:ret[('Bin',),3]") none none (some "c43-r1-RET:ret[('Bin',),4]") none none,
  mk (some "c43-r1-RET:ret[('Bstop',),12]") none none (some "c43-r1-RET:ret[('Bstop',),11]") none none,
  mk (some "c43-r1-RET:ret[('Bstop',),1]") (some "c43-r1-RET:ret[('Bstop',),2]") none none none none,
  mk (some "c43-r1-RET:ret[('Bstop',),2]") none none none none (some "c43-r1-RET:ret[('Bstop',),3]"),
  mk (some "c43-r1-RET:ret[('Bstop',),7]") none none none (some "c43-r1-RET:ret[('Bstop',),6]") none,
  mk (some "c43-r1-RET:ret[('Bstop',),8]") (some "c43-r1-RET:ret[('Bstop',),7]") none none none none,
  mk (some "c43-r1-RET:ret[('C',),11]") none (some "c43-r1-RET:ret[D,entry]") none none none,
  mk (some "c43-r1-RET:ret[('C',),9]") none none (some "c43-r1-RET:ret[('C',),10]") none none,
  mk (some "c43-r1-RET:ret[('Dcont',),0]") none none none none (some "c43-r1-RET:ret[D,cont]"),
  mk (some "c43-r1-RET:ret[('Dcont',),10]") (some "c43-r1-RET:ret[('Dcont',),9]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),11]") (some "c43-r1-RET:ret[('Dcont',),10]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),12]") (some "c43-r1-RET:ret[('Dcont',),11]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),13]") (some "c43-r1-RET:ret[('Dcont',),12]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),14]") (some "c43-r1-RET:ret[('Dcont',),13]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),15]") (some "c43-r1-RET:ret[('Dcont',),14]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),16]") (some "c43-r1-RET:ret[('Dcont',),15]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),17]") (some "c43-r1-RET:ret[('Dcont',),16]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),18]") (some "c43-r1-RET:ret[('Dcont',),17]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),19]") (some "c43-r1-RET:ret[('Dcont',),18]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),1]") (some "c43-r1-RET:ret[('Dcont',),0]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),20]") (some "c43-r1-RET:ret[('Dcont',),19]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),21]") (some "c43-r1-RET:ret[('Dcont',),20]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),22]") (some "c43-r1-RET:ret[('Dcont',),21]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),23]") (some "c43-r1-RET:ret[('Dcont',),22]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),24]") (some "c43-r1-RET:ret[('Dcont',),23]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),25]") (some "c43-r1-RET:ret[('Dcont',),24]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),26]") (some "c43-r1-RET:ret[('Dcont',),25]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),27]") (some "c43-r1-RET:ret[('Dcont',),26]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),28]") (some "c43-r1-RET:ret[('Dcont',),27]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),29]") (some "c43-r1-RET:ret[('Dcont',),28]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),2]") (some "c43-r1-RET:ret[('Dcont',),1]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),30]") (some "c43-r1-RET:ret[('Dcont',),29]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),33]") none none none (some "c43-r1-RET:ret[('Dcont',),32]") none,
  mk (some "c43-r1-RET:ret[('Dcont',),3]") (some "c43-r1-RET:ret[('Dcont',),2]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),4]") (some "c43-r1-RET:ret[('Dcont',),3]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),5]") (some "c43-r1-RET:ret[('Dcont',),4]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),6]") (some "c43-r1-RET:ret[('Dcont',),5]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),7]") (some "c43-r1-RET:ret[('Dcont',),6]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),8]") (some "c43-r1-RET:ret[('Dcont',),7]") none none none none,
  mk (some "c43-r1-RET:ret[('Dcont',),9]") (some "c43-r1-RET:ret[('Dcont',),8]") none none none none,
  mk (some "c43-r1-RET:ret[A,entry]") none none none (some "c43-r1-RET:ret[('Acont',),38]") none,
  mk (some "c43-r1-RET:ret[Ain,fork-in]") none none none (some "c43-r1-RET:ret[Ain,cont]") (some "c43-r1-RET:ret[Ain,stop]"),
  mk (some "c43-r1-RET:ret[Bin,stop]") none (some "c43-r1-RET:ret[Bin,cont]") none none (some "c43-r1-RET:ret[Bin,fork-in]"),
  mk (some "c43-r1-RET:ret[konn]") none none none (some "c43-r1-RET:ret[('Bstop',),27]") none
]

def nativeFamily : Tile.Construction.Family.Family String := Tile.Construction.Family.Family.ofList nativeKeys

end Tile.Construction.Family.OriginERetCDData



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- **A frame action**: for each of the four frames a permutation of the directions
and a permutation of the labels. -/
structure FrameAction (Label : Type) where
  /-- The direction permutation of frame `k`. -/
  rotDir : Fin 4 → Equiv.Perm (Direction 3)
  /-- The label permutation of frame `k`. -/
  rotLabel : Fin 4 → Equiv.Perm Label

namespace FrameAction

variable {Label : Type}

/-- The tile in frame `k`: its face `d` is the frame-0 face `(rotDir k)⁻¹ d`, relabelled. -/
def rotateTile (A : FrameAction Label) (k : Fin 4) (t : PhysicalTile 3 Label) :
    PhysicalTile 3 Label :=
  fun d => (t ((A.rotDir k).symm d)).map (A.rotLabel k)

@[simp] theorem rotateTile_apply (A : FrameAction Label) (k : Fin 4) (t : PhysicalTile 3 Label)
    (d : Direction 3) : A.rotateTile k t d = (t ((A.rotDir k).symm d)).map (A.rotLabel k) := rfl

/-- The direction permutation of a quarter turn. -/
def dirPerm (q : QuarterTurn) : Equiv.Perm (Direction 3) where
  toFun := q.rotateDirection
  invFun := q.inverse.rotateDirection
  left_inv := QuarterTurn.rotateDirection_inverse q
  right_inv := QuarterTurn.rotateDirection_inverse_right q

/-- Tag addition on tagged labels: `(l, j) ↦ (l, j + k)`. -/
def tagAdd (Label₀ : Type) (k : Fin 4) : Equiv.Perm (Label₀ × Fin 4) where
  toFun lj := (lj.1, lj.2 + k)
  invFun lj := (lj.1, lj.2 - k)
  left_inv := by
    have h : ∀ k j : Fin 4, j + k - k = j := by decide
    rintro ⟨l, j⟩
    simp [h]
  right_inv := by
    have h : ∀ k j : Fin 4, j - k + k = j := by decide
    rintro ⟨l, j⟩
    simp [h]

/-- The frame-0 tag. -/
def tag0 (Label₀ : Type) (l : Label₀) : Label₀ × Fin 4 := (l, 0)

/-- **The standard frame action** on tagged labels `Label₀ × Fin 4`: frame `k` turns
the faces by `ρ^k` and adds `k` to every tag. -/
def standard (Label₀ : Type) : FrameAction (Label₀ × Fin 4) where
  rotDir k := dirPerm (Tile.Construction.Native.QT.rhoPow k.val)
  rotLabel k := tagAdd Label₀ k

@[simp] theorem standard_rotDir_symm_apply (Label₀ : Type) (k : Fin 4) (d : Direction 3) :
    ((standard Label₀).rotDir k).symm d =
      (Tile.Construction.Native.QT.rhoPow k.val).inverse.rotateDirection d := rfl

@[simp] theorem standard_rotLabel (Label₀ : Type) (k : Fin 4) :
    (standard Label₀).rotLabel k = tagAdd Label₀ k := rfl

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

/-- **One frame**: the family turned into frame `k` alone (a family that the recipe stores
in a single rotated frame, such as `CBP d` in frame `(−d) mod 4`). -/
def frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) : Family Label :=
  F.map (A.rotateTile k)

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Family.Seed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

abbrev Label := String

/-- Direction order of the Python generator: `xm xp ym yp zm zp`. -/
def direction (k : Fin 6) : Direction 3 :=
  match k.val with
  | 0 => xm | 1 => xp | 2 => ym | 3 => yp | 4 => zm | _ => zp

def oppositeCode (k : Nat) : Nat := if k % 2 = 0 then k + 1 else k - 1

def directionName (k : Nat) : String :=
  match k with
  | 0 => "xm" | 1 => "xp" | 2 => "ym" | 3 => "yp" | 4 => "zm" | _ => "zp"

def bond (k : Nat) : GluePort Label := some ("SEED:" ++ directionName k)

def launch : String := "c43-r1-DRP:north[north17[base,lo[e,e:kDRP.c,3]]]"

/-- Five raw launch spellings, including both the plain and redundant `@S`. -/
def rawLaunch (k : Fin 5) : String :=
  launch ++ (match k.val with
    | 0 => "" | 1 => "@S" | 2 => "@E" | 3 => "@N" | _ => "@W")

/-- The six face entries of a tile, in the generator's direction order. -/
def tile (f : Fin 6 → GluePort Label) : PhysicalTile 3 Label := fun q =>
  if h : q = xm then f ⟨0, by decide⟩ else
  if h : q = xp then f ⟨1, by decide⟩ else
  if h : q = ym then f ⟨2, by decide⟩ else
  if h : q = yp then f ⟨3, by decide⟩ else
  if h : q = zm then f ⟨4, by decide⟩ else f ⟨5, by decide⟩

/-- A generic tree node: one parent and any subset of its other five sides. -/
def node (parent : Fin 6) (mask : Fin 32) : PhysicalTile 3 Label :=
  tile fun side =>
    if side = parent then bond (oppositeCode parent.val)
    else if Nat.testBit mask.val (if side.val < parent.val then side.val else side.val - 1)
      then bond side.val else none

/-- A root: non-up parent, launch on `zp`, and a subset of the other four sides. -/
def root (parent : Fin 5) (mask : Fin 16) (tag : Fin 5) : PhysicalTile 3 Label :=
  tile fun side =>
    if side.val = 5 then some (rawLaunch tag)
    else if side.val = parent.val then bond (oppositeCode parent.val)
    else if Nat.testBit mask.val (if side.val < parent.val then side.val else side.val - 1)
      then bond side.val else none

/-- A centre has any nonempty subset of the six seed bonds. -/
def centre (mask : Fin 63) : PhysicalTile 3 Label :=
  tile fun side => if Nat.testBit (mask.val + 1) side.val then bond side.val else none

/-- The 655 raw indices of `fixed_seed_family(LAUNCHES)`. -/
def rawFamily : Family Label where
  Index := (Fin 6 × Fin 32) ⊕ (Fin 5 × Fin 16 × Fin 5) ⊕ Fin 63
  gen
    | .inl (p, m) => node p m
    | .inr (.inl (p, m, t)) => root p m t
    | .inr (.inr m) => centre m

/-- Source normalization of the whole SEED_ROOT launch alphabet.  Other
seed-private labels are fixed. -/
def normalize (s : String) : String :=
  if s = launch ++ "@S" then launch else
  if s = launch ++ "@E" then launch ++ "@F3" else
  if s = launch ++ "@N" then launch ++ "@F2" else
  if s = launch ++ "@W" then launch ++ "@F1" else s

/-- Diagnostic DRP-launch SEED stock as a label map on the source family. -/
@[irreducible] def seedFamily : Family Label :=
  rawFamily.map (Tile.ATAM.GlueLift.liftTile normalize)

/-- The diagnostic family is the normalized image of the original raw family. -/
theorem seedFamily_eq :
    seedFamily = rawFamily.map (Tile.ATAM.GlueLift.liftTile normalize) := by
  unfold seedFamily
  rfl

end Tile.Construction.Family.Seed



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

abbrev FGlue := String × Fin 4

/-- Serialize the normalized frame label exactly as the source does. -/
def render (g : FGlue) : String :=
  if g.2.val = 0 then g.1 else g.1 ++ "@F" ++ toString g.2.val

/-- A component whose source labels all belong to frame zero. -/
def plainTagged (F : Family String) : Family FGlue :=
  F.lift (FrameAction.tag0 String)

end Tile.Construction.Family.F0TaggedCore



end

-- source: Tile.Construction.Family.SeedFrozenRoots
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedFrozenRoots

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.Seed

abbrev Label := String

def tdnLaunch : String :=
  "c43-r1-north[north17[base,lo[e,e:kTDN.12,3]]]"

/-- A source root with an arbitrary launch label.  The four selectable
non-parent, non-up faces use the same bit order as `Tile.Construction.Family.Seed.root`. -/
def rootAtLaunch (parent : Fin 5) (mask : Fin 16) (launch : String) :
    PhysicalTile 3 Label :=
  tile fun side =>
    if side.val = 5 then some launch
    else if side.val = parent.val then bond (oppositeCode parent.val)
    else if Nat.testBit mask.val (if side.val < parent.val then side.val else side.val - 1)
      then bond side.val else none

/-- The two extra keys in `U4-R5-v7g/manifest.json`, in its six-face order. -/
def tdnRoot (i : Fin 2) : PhysicalTile 3 Label :=
  if i.val = 0 then
    rootAtLaunch ⟨0, by decide⟩ ⟨8, by decide⟩ tdnLaunch
  else
    rootAtLaunch ⟨1, by decide⟩ ⟨8, by decide⟩ (tdnLaunch ++ "@F2")

/-- Source-derived odd roots (seed odd-branch repair, option a1): branch 1 (parent ym)
serves side `sideIdx 1 = 3` and launches `@F3`; branch 3 (parent yp) serves side 1 and
launches `@F1`. -/
def oddRoot (i : Fin 2) : PhysicalTile 3 Label :=
  if i.val = 0 then
    rootAtLaunch ⟨2, by decide⟩ ⟨8, by decide⟩ (tdnLaunch ++ "@F3")
  else
    rootAtLaunch ⟨3, by decide⟩ ⟨8, by decide⟩ (tdnLaunch ++ "@F1")

def tdnRoots : Family Label :=
  Tile.Construction.Family.Family.ofList [tdnRoot ⟨0, by decide⟩, tdnRoot ⟨1, by decide⟩,
    oddRoot ⟨0, by decide⟩, oddRoot ⟨1, by decide⟩]

/-- The committed DRP seed stock plus all four source-native TDN12 roots. -/
def seedFamily : Family Label := Tile.Construction.Family.Seed.seedFamily.union tdnRoots

end Tile.Construction.Family.SeedFrozenRoots



end



-- Prove2me | Definitions.hex_a5.hex_28.Def_Tile_Construction_FrameZero_Base_grp
-- name    : Tile_Construction_FrameZero_Base_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:08:54.055657+00:00
-- url     : https://prove2.me/theorems/a5288c05-a526-4170-8235-fed10f2e8f71
-- title:
--   FrameZero.Base and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.FrameZero.Words`, `Tile.Construction.FrameZero.ApexSeamRepair`, `Tile.Construction.FrameZero.Probe`, `Tile.Construction.FrameZero.Seed`, `Tile.Construction.FrameZero.Core`, `Tile.Construction.FrameZero.DropFamily`, `Tile.Construction.FrameZero.Base`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_FrameZero_Drop_writer_some`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Words.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ApexSeamRepair.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Probe.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Seed.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Core.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/DropFamily.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Base.lean

import Theorems.hex_d4.hex_56.Thm_Tile_Construction_FrameZero_Drop_writer_some
import Definitions.hex_f5.hex_dd.Def_Tile_Construction_Prefix_StockProbeLabels_grp
import Definitions.hex_e3.hex_94.Def_Tile_Construction_Labels_DRPString
import Definitions.hex_c2.hex_95.Def_Tile_Construction_Prefix_SealLN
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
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
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype

-- source: Tile.Construction.FrameZero.Words
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Words

open Tile.Construction.Passes.Out.CarriedWord

/-- Physical ABI encoding of the existing semantic symbols, including the
paired counter symbol's two consecutive six-bit digits. -/
def sourceSymBits : Sym → List Bool
  | .D x => [false,true,false,true,x,false]
  | .cnt b a => [false,false,false,false,b,false,false,false,false,false,a,false]
  | .S star => [false,false,false,true,star,false]
  | .B star dag => [false,false,true,true,star,dag]
  | .SEG live => [false,true,false,false,live,false]
  | .flag m em t => [true,decide (m ≠ .n),decide (m = .f),em,t,false]
  | .P x => [false,false,false,false,x,false]
  | .E => [false,false,true,false,false,false]

/-- Old B0 source: one all-equal target tile, first live side, turn zero. -/
def oldWord : List Bool := true ::
  ([.D false,.D false,.B false false,.B false false,
    .SEG true,.flag .f false false,.SEG false,.flag .f false false,
    .SEG false,.flag .f false false,.SEG false,.flag .f false false,.E] :
        List Sym).flatMap sourceSymBits

/-- Post-two-pass private source content. Counter2 retains pristine value1;
all working digits vanish. The sole target tile has flags f,n,f,n. -/
def privateContent : Content where
  n := 1
  dig := (false,false)
  cb := (List.range 15).map fun i => [(i == 1,false),(false,false)]
  tab := fun _ side => [if side.val % 2 = 0 then .f else .n]
  probe := [false,false,true]

/-- The travel terminal pass clears the only star; LIVE stays on side0. -/
def privateMarks : Marks where
  sstar := none
  bstar := none
  bdag := none
  live := some (1,0)
  em := none
  t := none

/-- Complete private source ABI word, retaining the leading synchronization bit. -/
def privateWord : List Bool :=
  true :: (render privateContent privateMarks).flatMap sourceSymBits

end Tile.Construction.FrameZero.Words



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

/-- The installed terminal fork of frame `j` after the repair (lane of side `j + 2`). -/
def seamFork (j : Fin 4) (p : Bool) : PhysicalTile 3 String := newFork j (j + 2) p

/-- Frame two already carries the side-zero seam: nothing changes there. -/
theorem seamFork_two (p : Bool) : seamFork 2 p = oldFork 2 p :=
  side_zero_unchanged p

theorem oldFork_false_ne_true (j : Fin 4) : oldFork j false ≠ oldFork j true := by
  fin_cases j <;> decide +kernel

/-- Frame-`j` catalog repair: replace exactly the two old forks of frame `j`. -/
def seamRepair (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if t = oldFork j true then seamFork j true
  else if t = oldFork j false then seamFork j false
  else t

theorem seamRepair_oldFork (j : Fin 4) (p : Bool) :
    seamRepair j (oldFork j p) = seamFork j p := by
  unfold seamRepair
  cases p
  · rw [if_neg (oldFork_false_ne_true j), if_pos rfl]
  · rw [if_pos rfl]

theorem seamRepair_of_ne (j : Fin 4) (t : PhysicalTile 3 String)
    (h1 : t ≠ oldFork j true) (h2 : t ≠ oldFork j false) : seamRepair j t = t := by
  unfold seamRepair
  rw [if_neg h1, if_neg h2]

/-- The first tile of the RACE55 apex route of side `s`, in the installed frame 2.
This is `Tile.Construction.Intake.TailConcrete.apexTile s par 0` by definition. -/
def apexHead (s : Fin 4) (par : Bool) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s, .apex par 0))

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Apply the side-zero repair exactly when the original source tile is a
terminal decision fork. All other source station tiles retain their faces. -/
def repair (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if Tile.Construction.Prefix.InventoryRepair.terminalFork t then
      Tile.Construction.Prefix.InventoryRepair.sideZeroFork t else t

/-- Source station family with repaired terminal forks; no fixture indices. -/
def stationFamily : Tile.Construction.Family.Family String :=
    Tile.Construction.Prefix.ProbeFamily.stringFamily.map repair

/-- The legacy bridge is the only removed reset source phase. Forks and the
all-blank occupancy guard remain. -/
def keepReset : Tile.Construction.Prefix.ProbeResetLN.Role → Bool
  | .serial _ .bridge _ => false
  | _ => true

/-- Nonstation source reset roles after deleting the legacy bridge phase. -/
def resetFamily : Tile.Construction.Family.Family String where
  Index := {r : Tile.Construction.Prefix.ProbeResetLN.Role // keepReset r = true}
  gen := fun r => Tile.Construction.Prefix.ProbeResetLN.faces r.1

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Source support masks in `xm,xp,ym,yp,zm,zp` bit order. The singleton
`000010` is BLOCKER; the other shapes are SUPPORT_MASK placements. -/
def supportShapes : List Nat :=
  [2, 20, 25, 29, 36, 40, 45, 52, 53, 56, 57, 60]

/-- The LEG mask index stores its six-bit shape one below the natural mask. -/
def placedSupport (m : Fin 63) : Bool := supportShapes.contains (m.val + 1)

/-- Select only LEG support roles placed by the source seed. -/
def keepSupport : Tile.Construction.Labels.LegSource.Role → Bool
  | .support m => placedSupport m
  | _ => false

/-- The Z10B support family is a restriction of LEG's structural role list. -/
def legSupportFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList ((Tile.Construction.Labels.LegSource.roles.filter
      keepSupport).map
    Tile.Construction.Labels.LegSource.tile)

/-- The source word controller roles through FINAL_COMPLETION. -/
def controllerRoles : List Tile.Construction.Labels.LegSource.Role :=
  [.root, .fork, .take false, .take true, .east false, .east true,
   .join false, .join true, .done false, .done true, .completion]

/-- Exact structural controller family, with no unrestricted support masks. -/
def controllerFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.ofList (controllerRoles.map
      Tile.Construction.Labels.LegSource.tile)

/-- After `b_seed` removes its future gate bond, GATE_PREDECESSOR retains
only the word predecessor port on `xm`. -/
def predecessorTile : PhysicalTile 3 String :=
  Tile.Construction.Family.FamiliesSmall.mk
      (some (Tile.Construction.Labels.LegSource.spell .predecessor))
    none none none none none

def predecessorFamily : Tile.Construction.Family.Family String :=
    Tile.Construction.Family.Family.ofList [predecessorTile]

/-- The private replay's root glue is DRP7-relabelled and then private-rekeyed
from the source's even DRP.c north port at level three. -/
def privateRootGlue : String :=
  "DRP7_Q6SER_PRIVATE:" ++
    Tile.Construction.Prefix.DropSource.prefixLabel "DRP7"
      (Tile.Construction.Prefix.DropSource.prefixLabel "DRP"
        (Tile.Construction.Prefix.DropSource.northPortSpell
          (.lo false .bad 3)))

/-- DRP7_Q6SER_ROOT carries the private launch only on `zp`. -/
def rootTile : PhysicalTile 3 String :=
  Tile.Construction.Family.FamiliesSmall.mk none none none none none (some privateRootGlue)

def rootFamily : Tile.Construction.Family.Family String :=
    Tile.Construction.Family.Family.ofList [rootTile]

/-- The complete source seed block: support, word control, gate predecessor,
and private DROP7 root. -/
def family : Tile.Construction.Family.Family String :=
  ((legSupportFamily.union controllerFamily).union predecessorFamily).union rootFamily

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- The existing odd-station, reset, return, seal and repaired PROBE components. -/
def coreFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Prefix.OddFamily.stringFamily.union
    (Tile.Construction.Prefix.WorkingReset.family.union
      (Tile.Construction.Prefix.Return.family.union
        (Tile.Construction.Prefix.SealLN.family.union
          (Tile.Construction.FrameZero.Probe.stationFamily.union
              Tile.Construction.FrameZero.Probe.resetFamily))))

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- The source word-provider origin formula, independently of generated seeds. -/
def sourceOrigin (bits : List Bool) : Int := 2 + 3 * (bits.length : Int)

/-- Total executable output of the actual source writer; the proof removes
its failure case without choosing a list or supplying a default. -/
def writerOutput (bits : List Bool) (ox y : Int) (launch : String) : List TileAt :=
  (writer bits ox y launch).get (by
    obtain ⟨out, h⟩ := writer_some bits ox y launch
    simp [h])

/-- The old/public source occurrence list. -/
def oldTiles : List TileAt := writerOutput Tile.Construction.FrameZero.Words.oldWord
  (sourceOrigin Tile.Construction.FrameZero.Words.oldWord) 0
      (Tile.Construction.Labels.DRPString.oldLaunch false)

/-- The private source call before its outer namespace map. -/
def privateRawTiles : List TileAt := writerOutput Tile.Construction.FrameZero.Words.privateWord
  (sourceOrigin Tile.Construction.FrameZero.Words.privateWord) 0
      Tile.Construction.Labels.DRPString.portLabel

/-- Total private occurrence list, preserving only its designated public launch. -/
def privateTiles : List TileAt :=
  privateRawTiles.map (privateTile Tile.Construction.Labels.DRPString.portLabel)

/-- Occurrences, not deduplicated keys, index the source family. Family.stock
performs the existing physical-face quotient, retaining every source tile. -/
def occurrenceFamily (out : List TileAt) : Tile.Construction.Family.Family String where
  Index := Fin out.length
  gen := fun i => (out[i]).2

/-- Old B0 writer family, with its actual old source word and launch. -/
def oldFamily : Tile.Construction.Family.Family String := occurrenceFamily oldTiles

/-- Private Q6SER writer family, with its actual longer source word and launch. -/
def privateFamily : Tile.Construction.Family.Family String := occurrenceFamily privateTiles

/-- Both retained source writers in Z10B. -/
def family : Tile.Construction.Family.Family String := oldFamily.union privateFamily

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- The complete source-role union before any installed frame is applied. -/
def base : Tile.Construction.Family.Family String :=
  Tile.Construction.FrameZero.Seed.family.union
    (Tile.Construction.FrameZero.Drop.family.union Tile.Construction.FrameZero.Core.coreFamily)

end Tile.Construction.FrameZero.Z10BStructural



end



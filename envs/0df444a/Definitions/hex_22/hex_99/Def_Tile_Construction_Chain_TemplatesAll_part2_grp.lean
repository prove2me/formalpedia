-- Prove2me | Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
-- name    : Tile_Construction_Chain_TemplatesAll_part2_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:28:02.85662+00:00
-- url     : https://prove2.me/theorems/22993a42-8145-5878-9278-af300638763a
-- title:
--   Chain.TemplatesAll and 7 more modules
-- statement:
--   Definition layer of 8 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Chain.CrossSiteKinds`, `Tile.Construction.Chain.Render`, `Tile.Construction.Chain.ProbeTailRouteChain`, `Tile.Construction.Chain.ProbeCut`, `Tile.Construction.Chain.ProbeTailScheduleEntryPieces`, `Tile.Construction.Chain.TableEqsLiftPass`, `Tile.Construction.Chain.ProbeTailNonblankFaces`, `Tile.Construction.Chain.TemplatesAll`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Chain_TemplatesAll_outCells_box`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/CrossSiteKinds.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Render.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeTailRouteChain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeCut.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeTailScheduleEntryPieces.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TableEqsLiftPass.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeTailNonblankFaces.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TemplatesAll.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d1.hex_c7.Def_Tile_Construction_FrameZero_String
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
import Definitions.hex_bd.hex_25.Def_Tile_Construction_Chain_TableEqsLift
import Definitions.hex_a0.hex_bc.Def_Tile_Construction_Chain_Templates_part2
import Definitions.hex_04.hex_2d.Def_Tile_Construction_Passes_Lift_ProbeTailScheduleEntryFaces
import Definitions.hex_ad.hex_9b.Def_Tile_Construction_Probe_SeamStartSafe
import Theorems.hex_48.hex_18.Thm_Tile_Construction_Chain_TemplatesAll_outCells_box

-- source: Tile.Construction.Chain.CrossSiteKinds
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSiteKinds

open Tile.Construction.Chain.RetentionHome (Site)

open Tile.Construction.Chain.RetentionHome (leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.Footprint

/-- The generated role attached to each of the five crossing sites. -/
def siteTag : Site → GenKind
  | .c0tdn | .c1tdn | .c3tdn => .tdn
  | .c3stage4 | .c3stage5 => .travel

end Tile.Construction.Chain.CrossSiteKinds



end

-- source: Tile.Construction.Chain.Render
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Render

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The preceding move is adjacent and shares a label with its child; the
direction points from the child to the parent. -/
def SParent (parent child : PhysicalMove 3 String) : Prop :=
  ∃ e : Direction 3, Position.translate e.step child.1 = parent.1 ∧
    ∃ l : String, child.2 e = some l ∧ parent.2 e.opposite = some l

def rootTile : PhysicalTile 3 String :=
    Tile.Construction.Prefix.ProbeTailRouteChainReceiver.exitTileT

theorem root_mem : rootTile ∈
    Tile.Construction.Prefix.ProbeTailRouteChainReceiver.chainExitStock :=
  Finset.mem_insert_self _ _

/-- Unit-strength source system over the CHAIN stock, used only to read the
static label facts out of the CHAIN route certificate. -/
noncomputable def sourceSystem : System 3 String where
  glue := ⟨fun _ => 1⟩
  tileSet := Tile.Construction.Prefix.ProbeTailRouteChainReceiver.chainExitStock
  seed := System.SingletonRoot.raw 0 rootTile
  temperature := 1
  temperature_pos := Nat.one_pos
  seed_finite := by rw [System.SingletonRoot.raw_support]; exact Set.finite_singleton _
  seed_isAssembly := System.SingletonRoot.raw_isAssembly _ _
  seed_usesOnly := by
    intro p t ht
    by_cases hp : p = 0
    · subst p
      rw [System.SingletonRoot.raw_root] at ht
      exact Option.some.inj ht ▸ root_mem
    · rw [System.SingletonRoot.raw_of_ne rootTile hp] at ht
      cases ht
  seed_stable := stable_one_of_bindingConnected
    (System.SingletonRoot.raw_bindingConnected _ _ _)

def zmD : Direction 3 := ⟨2, .negative⟩

def zpD : Direction 3 := ⟨2, .positive⟩

/-- The seam repair fixes the frame-`(s+2)` image of `u`. -/
def Fixed (s : Fin 4) (u : PhysicalTile 3 String) : Prop :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile (s + 2) u) =
      Tile.Construction.Frames.Frozen.tile (s + 2) u

end

end Tile.Construction.Chain.Render



end

-- source: Tile.Construction.Chain.ProbeTailRouteChain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailRouteChain

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

abbrev NumTile := PhysicalTile 3 Tile.Construction.Prefix.Q6serGen.Label

abbrev NumMove := PhysicalMove 3 Tile.Construction.Prefix.Q6serGen.Label

abbrev StrMove := PhysicalMove 3 String

abbrev Entry := Tile.Construction.Chain.Chain.Entry

/-- The old numeric tile renamed to its source String spelling.  This is used
only in occurrence correspondence proofs, never as the definition of the
structural route. -/
noncomputable def liftN (t : NumTile) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.FrameZero.String.labelName t

/-- A structural route occurrence records its cell and semantic node. -/
structure Ann where
  pos : Position 3
  node : Node

/-- Physical move represented by an annotated occurrence. -/
def Ann.move (a : Ann) : StrMove := (a.pos, nodeTile a.node)

/-- One intrinsic structural CHAIN piece. -/
def pmA (x : CKind × ℤ) : List Ann :=
  List.zipWith
    (fun c r =>
      { pos := Tile.Construction.Chain.Chain.cellPos
          (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col x.2) c)
        node := .role r })
    ((chainTmpl x.1).map Tile.Construction.Chain.Chain.Entry.cell)
    (Tile.Construction.Passes.Lift.ChainStock.roles x.1)

/-- Structural annotated route of a piece list. -/
def routeA : List (CKind × ℤ) → List Ann
  | [] => []
  | x :: xs => pmA x ++ routeA xs

/-- The eight source pieces, excluding `X`. -/
def chainPieces (n m : ℕ) : List (CKind × ℤ) :=
  (.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (Tile.Construction.Chain.Chain.mtail n ++
      (Tile.Construction.Chain.Chain.qtail 2 n ++ Tile.Construction.Chain.Chain.wtail n m))

/-- The intrinsic source CHAIN walk. -/
def walkA (n m : ℕ) : List Ann := routeA (chainPieces n m)

def walkMovesT (n m : ℕ) : List StrMove := (walkA n m).map Ann.move

/-- First semantic node of each kind. -/
def headNode : CKind → Node
  | .P => .role (.inl (.inl ⟨.tail, ⟨0, by decide⟩⟩))
  | .F => .role (.inl (.inl ⟨.lowerFirst, ⟨0, by decide⟩⟩))
  | .M => .role (.inl (.inl ⟨.lowerMiddle, ⟨0, by decide⟩⟩))
  | .HE => .role (.inl (.inl ⟨.head, ⟨0, by decide⟩⟩))
  | .Q => .role (.inr (.inl (.middle ⟨0, by decide⟩)))
  | .TC => .role (.inr (.inl (.terminal ⟨0, by decide⟩)))
  | .W => .role (.inr (.inr (.west ⟨0, by decide⟩)))
  | .HS => .role (.inr (.inr (.head ⟨0, by decide⟩)))
  | .X => .exit

/-- Annotated first move of a kind at column `c`. -/
def headA (k : CKind) (c : ℤ) : Ann :=
  { pos := Tile.Construction.Chain.Chain.cellPos
      (Tile.Construction.Chain.Chain.addCell (Tile.Construction.Chain.Chain.col c)
        (Tile.Construction.Chain.Chain.headE k).cell)
    node := headNode k }

/-- Corrected final move. -/
def exitA (n m : ℕ) : Ann := headA .X ((n : ℤ) - m)

def exitT (n m : ℕ) : StrMove := (exitA n m).move

/-- Real external CHAIN blockers. -/
abbrev chainBlockers (n m : ℕ) : Finset (Position 3) :=
  Tile.Construction.Chain.Chain.blockerSet n m

/-- A numeric walk occurrence and an annotated source occurrence arise from
one entry and one source role of a non-`X` template. -/
def WalkRel (u : NumMove) (a : Ann) : Prop :=
  ∃ k c e r,
    k ≠ .X ∧ e ∈ chainTmpl k ∧
    u = Tile.Construction.Chain.Chain.dec
      (Tile.Construction.Chain.Chain.atE (Tile.Construction.Chain.Chain.col c) e) ∧
    a.pos = u.1 ∧ a.node = .role r ∧
    liftN (Tile.Construction.Chain.Chain.dec e).2 = Tile.Construction.Passes.Lift.ChainStock.faces r

/-- Relation needed for a possible next occurrence. -/
def NodeRel (u : NumMove) (a : Ann) : Prop :=
  a.pos = u.1 ∧ liftN u.2 = nodeTile a.node

/-- The input-side occupied condition for the first annotated occurrence. -/
def EntryBlocked (occ : Finset (Position 3)) : List Ann → Prop
  | [] => True
  | a :: _ => nbr a.pos (nodeInF a.node) ∈ occ

inductive Pair where
  | PF | FM | MM | MHE | HEQ | QQ | QTC | TCW | WW | WHS | HSX
  deriving DecidableEq

end

end Tile.Construction.Chain.ProbeTailRouteChain



end

-- source: Tile.Construction.Chain.ProbeCut
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeCut

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe

/-- **The chain's positional effect**: it may, and must, have written exactly
`walkMoves n m` when it completes.  The PROBE6 launch cell it exposes as its
exit is *not* in this effect — the next pass (PROBE6) owns that placement,
matching the `DeclaredPass` seam rule (`Tile.ATAM.DeclaredPass`, "The seam
rule"). -/
def chainEffect (n m : ℕ) : Effect 3 where
  mayWrite := ((walkMoves n m).map Prod.fst).toFinset
  mustWrite := ((walkMoves n m).map Prod.fst).toFinset
  must_subset := le_refl _

/-- Offset of the whole probe row. The positive `32 * w.length` compensates
for the first station's negative-pitch origin; y and z are the chain frame. -/
def probe0Offset (n m : ℕ) (w : List Bool) : Position 3 :=
  pos (32 * ((n : ℤ) - m + w.length)) 17 (-14)

end Tile.Construction.Chain.ProbeCut



end

-- source: Tile.Construction.Chain.ProbeTailScheduleEntryPieces
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailScheduleEntryPieces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset (colT)

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- The piece list of the chain. -/
def chainParts (C M : ℕ) : List (CKind × ℤ) :=
  (.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))

/-- The probe pass of row `k`. -/
abbrev rowIdx (C M : ℕ) (ds : List Bool) (k : ℕ) : List IdxEntry :=
  probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial (probeWord (rowWord ds k))

/-- The reset after row `k`, in absolute coordinates. -/
abbrev resetAbs (C M : ℕ) (ds : List Bool) (k : ℕ) : List IdxEntry :=
  shiftEntries (rowOffsetKey C M ds k) (resetIdx (rowParity k) (probeTail ds k).length)

end Tile.Construction.Chain.ProbeTailScheduleEntryPieces



end

-- source: Tile.Construction.Chain.TableEqsLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TableEqsLiftPass

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

open Tile.Construction.Chain.LiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead liftPass stations route outPre outSegE outSegW outHead outRoute)

open Tile.Construction.Chain.TableEqsLift

open Tile.Construction.Chain.TdmBox (sufStations sufStations_lt tdmSched tdmLocal stationPart prefixPart segPart headPart tdmLocal_cAt_slot)

/-- Stations of `v`: the station of suffix length `m` at `32 (n - m)`. -/
def stationsOf (Q : Bool → List C) (n : ℕ) (v : List Bool) : List C :=
  (sufStations v).flatMap fun t => sxL (32 * ((n : ℤ) - t.2)) (Q t.1)

/-- Return segments of `v`: the one of suffix length `m` at `32 m`, east iff `m = n`. -/
def segsOf (Q : Bool → List C) (n : ℕ) (v : List Bool) : List C :=
  (sufStations v).flatMap fun t => sxL (32 * (t.2 : ℤ)) (Q (decide (t.2 = n)))

end Tile.Construction.Chain.TableEqsLiftPass



end

-- source: Tile.Construction.Chain.ProbeTailNonblankFaces
section

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeTailNonblankFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Passes.Lift.ProbeTailScheduleEntryFaces

open Tile.Construction.Probe.SeamStartSafe (forkRows)

/-- Outside the probe stations, every nonblank source face has a reference
receiver, and no entry is a terminal fork row. -/
def regularB (es : List IdxEntry) : Bool :=
  es.all fun u =>
    decide (u.2 ∉ forkRows) &&
      (directions 3).all fun d =>
        decide ((stock.rowAt u.2).code d = 0) || liveB u.2 d

end Tile.Construction.Chain.ProbeTailNonblankFaces



end

-- source: Tile.Construction.Chain.TemplatesAll
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplatesAll

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.RetentionHome (Lz)

open Tile.Construction.Model.Scale (Pt)

/-- **All the generator boxes**, from the tables. -/
def genBoxes (n : ℕ) : GenBoxes n where
  out := fun _ => outCells n
  out_box := fun _ u hu => outCells_box n u hu
  lift := fun _ => liftCells n
  lift_box := fun _ u hu => liftCells_box n u hu
  tdm := fun _ => tdmCells n
  tdm_box := fun _ u hu => tdmCells_box n u hu
  trvRoute := fun _ => trvRouteCells n
  trvRoute_box := fun _ u hu => trvRouteCells_box n u hu

/-- **The own-chain templates of an R5 block**, every kind from its generator table. -/
def chainTemplates (n : ℕ) : ChainTemplates n := genTemplates n (genBoxes n)

end Tile.Construction.Chain.TemplatesAll



end


